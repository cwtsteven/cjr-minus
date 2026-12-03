#!/usr/bin/env python3
"""Check Lean-emitted threads/futures against native Cangjie 1.0.5.

Run `lake exe test-threads` first. No racing native programs or timing-based
visibility experiments are used to infer memory-model guarantees.
"""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import tempfile

sys.dont_write_bytecode = True
from native_printer import toolchain

ROOT = Path(__file__).resolve().parents[1]
MARKER = "An exception has occurred:"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source-dir", type=Path, default=ROOT / ".lake/thread-output")
    parser.add_argument("--report", type=Path)
    args = parser.parse_args()
    cases = json.loads((args.source_dir / "manifest.json").read_text())
    if not cases:
        raise RuntimeError("No thread programs were emitted")
    with tempfile.TemporaryDirectory(prefix="cjr-native-threads-") as temporary:
        work = Path(temporary)
        compiler, env = toolchain(work)
        observations = []
        for case in cases:
            name = case["name"]
            if not name.replace("_", "").isalnum() or case["outcome"] not in ("done", "raised"):
                raise RuntimeError(f"Invalid manifest entry: {case!r}")
            emitted = (args.source_dir / f"{name}.cj").read_text()
            source = emitted
            expected_exit = 1 if case["outcome"] == "raised" else 0
            if case["outcome"] == "done":
                if not isinstance(case["expected"], int):
                    raise RuntimeError(f"Invalid integer result: {case!r}")
                prefix, marker, _ = source.rpartition("\nmain(): Unit {")
                if not marker:
                    raise RuntimeError(f"No emitted main: {name}")
                source = prefix + ("\nmain(): Int64 {\n"
                    f"    if (runCase() == {case['expected']}) {{ 0 }} else {{ 1 }}\n}}\n")
            path, binary = work / f"{name}.cj", work / name
            path.write_text(source)
            compiled = subprocess.run([str(compiler), str(path), "-o", str(binary)],
                cwd=work, env=env, capture_output=True, text=True, timeout=60)
            if compiled.returncode:
                raise RuntimeError(f"{name}: compile failed\n{compiled.stdout}{compiled.stderr}")
            executed = subprocess.run([str(binary)], cwd=work, env=env,
                capture_output=True, text=True, timeout=10)
            if executed.returncode != expected_exit or executed.stdout:
                raise RuntimeError(f"{name}: unexpected outcome {executed.returncode}\n"
                    f"{executed.stdout}{executed.stderr}")
            if executed.stderr.count(MARKER) != case["failures"] or (not case["failures"] and executed.stderr):
                raise RuntimeError(f"{name}: unexpected failure diagnostics\n{executed.stderr}")
            observations.append({"name": name, "outcome": case["outcome"],
                "expected": case.get("expected"), "run_exit": executed.returncode,
                "diagnostics": executed.stderr.count(MARKER),
                "emitted_source_sha256": hashlib.sha256(emitted.encode()).hexdigest(),
                "asserted_source_sha256": hashlib.sha256(source.encode()).hexdigest()})
            print(f"PASS {name}: native outcome agrees with Lean", flush=True)
        for name in ("reject_capture", "reject_transitive", "reject_nested"):
            source = (args.source_dir / f"{name}.cj").read_text()
            path = work / f"{name}.cj"
            path.write_text(source)
            compiled = subprocess.run([str(compiler), str(path), "-o", str(work / name)],
                cwd=work, env=env, capture_output=True, text=True, timeout=60)
            if not compiled.returncode or "mutable" not in (compiled.stdout + compiled.stderr).lower():
                raise RuntimeError(f"{name}: expected mutable-capture rejection\n{compiled.stdout}{compiled.stderr}")
            observations.append({"name": name, "outcome": "capture_rejected",
                "compile_exit": compiled.returncode, "source_sha256": hashlib.sha256(source.encode()).hexdigest()})
            print(f"PASS {name}: native compiler also rejects capture", flush=True)
        if args.report:
            version = subprocess.check_output([str(compiler), "--version"], env=env, text=True).strip()
            args.report.write_text(json.dumps({"compiler": version,
                "evidence": "Native outcomes and capture diagnostics; not exhaustive schedules or a normative memory-model proof",
                "cases": observations}, indent=2) + "\n")
    print(f"All {len(cases)} thread programs and three capture rejections agree with Cangjie 1.0.5.")


if __name__ == "__main__":
    main()
