#!/usr/bin/env python3
"""Compare fresh Lean emission with the published sources and test with Cangjie 1.0.5."""
import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile

from native_printer import MARKER, ROOT, toolchain

SOURCES = ROOT / "generated/cangjie/concurrency"
# Observation expression, allowed lines, child diagnostics per call.
TICKETS = '"${v.first},${v.second},${v.count}"'
BALANCES = '"${v.a},${v.b}"'
CASES = {
    "tickets_atomic": (TICKETS, {"0,1,2", "1,0,2"}, 0),
    "tickets_split_lock": (TICKETS, {"0,1,2", "1,0,2", "0,0,1"}, 0),
    "sum_joined": ("v", {"10"}, 0),
    "sum_early_read": (None, set(), 0),  # Intentional data race. Exercise the checked Lean witness.
    "transfer_ordered": (BALANCES, {"8,12"}, 0),
    "transfer_source_first": (BALANCES, {"8,12"}, 0),
    "shared_recovery": ("v", {"42"}, 1),
}


def compile_source(work, compiler, env, name, source):
    path = work / f"{name}.cj"
    binary = work / name
    path.write_bytes(source)
    subprocess.run([compiler, path, "-o", binary], cwd=work, env=env, check=True, timeout=60)
    return binary


def execute(binary, env, timeout, failures):
    run = subprocess.run([binary], cwd=binary.parent, env=env, capture_output=True,
                         text=True, timeout=timeout)
    if run.returncode or run.stderr.count(MARKER) != failures or (not failures and run.stderr):
        raise RuntimeError(f"{binary.name} exited {run.returncode}\n{run.stdout}{run.stderr}")
    return run.stdout.splitlines()


def forced_interleaving(name, work, compiler, env, observer_source):
    """Constrain one interleaving in a separate copy of the native observer."""
    source = observer_source.decode()

    def insert_after(anchor, extra, count=1):
        nonlocal source
        if source.count(anchor) != count:
            raise RuntimeError(f"{name}: scheduling point changed: {anchor!r}")
        source = source.replace(anchor, anchor + extra)

    if name == "tickets_split_lock":
        insert_after("func runCase(): Tickets {", "\n    let gate = Barrier(2)")
        insert_after("let old = synchronized(mutex) {\n            counter.value\n        }",
                     "\n        gate.wait()", count=2)
    elif name == "sum_early_read":
        source = "import std.sync.*\n" + source
        insert_after("func runCase(): Int64 {", "\n    let gate = SyncCounter(1)")
        insert_after("let b = spawn { =>", "\n        gate.waitUntilZero()")
        insert_after("let r = slots.right", "\n    gate.dec()")
    else:
        source = "import std.fs.*\n" + source
        insert_after("func runCase(): Balances {", "\n    let gate = Barrier(2)")
        for worker, lock in [("a", "lockA"), ("b", "lockB")]:
            insert_after(f"let {worker} = spawn {{ =>\n        synchronized({lock}) {{",
                         f'\n            gate.wait()\n            File.create("{worker}-holds-{lock}")')

    binary = compile_source(work, compiler, env, name + "_forced", source.encode())
    if name != "transfer_source_first":
        lines = execute(binary, env, 10, 0)
        expected = "0,0,1" if name == "tickets_split_lock" else "3"
        if lines != [expected]:
            raise RuntimeError(f"{name}: forced result {lines!r}, expected {expected!r}")
        return {"values": lines}
    try:
        run = subprocess.run([binary], cwd=work, env=env, capture_output=True, timeout=5)
    except subprocess.TimeoutExpired as exc:
        markers = sorted(p.name for p in work.glob("*-holds-*"))
        if markers != ["a-holds-lockA", "b-holds-lockB"] or exc.stdout or exc.stderr:
            raise RuntimeError(f"{name}: timed out without both lock markers: {markers!r}") from exc
        return {"markers": markers, "timeout_seconds": 5}
    raise RuntimeError(f"{name}: forced lock cycle exited: {run.returncode}, {run.stdout!r}, {run.stderr!r}")


def test_case(name, work, compiler, env, rounds):
    expr, allowed, failures = CASES[name]
    key = "thread_shared_recovery" if name == "shared_recovery" else "litmus_" + name
    fresh = work / f"fresh_{name}.cj"
    subprocess.run([ROOT / ".lake/build/bin/cjr", "--emit", key, fresh], check=True)
    source = fresh.read_bytes()
    if source != (SOURCES / f"{name}.cj").read_bytes():
        raise RuntimeError(f"{name}: checked-in Cangjie differs from freshly emitted source")
    binary = compile_source(work, compiler, env, name, source)
    record = {"case": name, "sha256": hashlib.sha256(source).hexdigest(), "compiled": True}
    before_main, marker, _ = source.rpartition(b"\nmain(): Unit {")
    if not marker:
        raise RuntimeError(f"Missing emitted main for {name}")
    if name in ("tickets_split_lock", "sum_early_read", "transfer_source_first"):
        one_call = f'\nmain(): Unit {{ let v = runCase(); println({expr or "v"}) }}\n'
        record["controlled_probe"] = forced_interleaving(name, work, compiler, env,
                                                        before_main + one_call.encode())
    if expr is None:
        return dict(record, original_main="compile_only")

    may_block = name == "transfer_source_first"
    try:
        if execute(binary, env, 5, failures):
            raise RuntimeError(f"{name}: unexpected output from emitted main")
        record["original_main"] = "exit_0"
    except subprocess.TimeoutExpired:
        if not may_block:
            raise
        record["original_main"] = "timeout_5s"

    # Only the observer's entry point differs. Keep runCase and both workers byte-for-byte.
    calls = 1 if may_block or failures else rounds
    probe = f'\nmain(): Unit {{\n    for (_ in 0..{calls}) {{\n        let v = runCase()\n        println({expr})\n    }}\n}}\n'
    observer = compile_source(work, compiler, env, name + "_observe", before_main + probe.encode())
    frequencies = Counter()
    timeouts = 0
    attempts = 12 if may_block else 1
    for _ in range(attempts):
        try:
            lines = execute(observer, env, 5 if may_block else 60, failures * calls)
        except subprocess.TimeoutExpired:
            if not may_block:
                raise
            timeouts += 1
            continue
        if len(lines) != calls or set(lines) - allowed:
            raise RuntimeError(f"{name}: unexpected result counts {dict(Counter(lines))}")
        frequencies.update(lines)
    return dict(record, observer_calls=calls * attempts, values=dict(sorted(frequencies.items())),
                timeouts=timeouts, child_diagnostics_per_completed_call=failures)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--rounds", type=int, default=1000)
    parser.add_argument("--report", type=Path)
    args = parser.parse_args()
    if args.rounds < 1:
        parser.error("--rounds must be positive")
    with tempfile.TemporaryDirectory(prefix="cjr-litmus-") as temporary:
        work = Path(temporary)
        compiler, env = toolchain(work)
        version = subprocess.check_output([compiler, "--version"], env=env, text=True).strip()
        cases = []
        for name in CASES:
            case = test_case(name, work, compiler, env, args.rounds)
            cases.append(case)
            print(json.dumps(case), flush=True)
    if args.report:
        args.report.write_text(json.dumps({"compiler": version, "cases": cases}, indent=2) + "\n")


if __name__ == "__main__":
    main()
