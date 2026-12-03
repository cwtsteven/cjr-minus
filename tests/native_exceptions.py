#!/usr/bin/env python3
"""Compare Lean-checked, emitted exception programs with native Cangjie 1.0.5.

Run `lake exe test-exceptions` first to emit sources and their asserted results.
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


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source-dir", type=Path, default=ROOT / ".lake/exception-output")
    parser.add_argument("--report", type=Path, help="Record successful native comparisons")
    args = parser.parse_args()
    cases = json.loads((args.source_dir / "manifest.json").read_text())
    if not cases:
        raise RuntimeError("No exception cases were emitted")
    with tempfile.TemporaryDirectory(prefix="cjr-native-exceptions-") as temporary:
        work = Path(temporary)
        compiler, env = toolchain(work)
        observations = []
        for case in cases:
            name, expected = case["name"], case["expected"]
            if not isinstance(expected, int) or not name.replace("_", "").isalnum():
                raise RuntimeError(f"Invalid emitted test manifest entry: {case!r}")
            source = (args.source_dir / f"{name}.cj").read_text()
            prefix, marker, _ = source.rpartition("\nmain(): Unit {")
            if not marker or "/* unsupported:" in source:
                raise RuntimeError(f"Unsupported or malformed emitted source: {name}")
            assertion = ("\nmain(): Int64 {\n"
                         f"    if (runCase() == {expected}) {{ 0 }} else {{ 1 }}\n}}\n")
            path = work / f"{name}.cj"
            path.write_text(prefix + assertion)
            binary = work / name
            compiled = subprocess.run([str(compiler), str(path), "-o", str(binary)],
                                      cwd=work, env=env, capture_output=True, text=True, timeout=60)
            if compiled.returncode:
                raise RuntimeError(f"{name}: compile failed\n{compiled.stdout}{compiled.stderr}")
            executed = subprocess.run([str(binary)], cwd=work, env=env, capture_output=True,
                                      text=True, timeout=10)
            if executed.returncode or executed.stdout or executed.stderr:
                raise RuntimeError(f"{name}: result mismatch, exit {executed.returncode}\n"
                                   f"{executed.stdout}{executed.stderr}")
            observations.append({"name": name, "expected": expected,
                "emitted_source_sha256": hashlib.sha256(source.encode()).hexdigest(),
                "asserted_source_sha256": hashlib.sha256((prefix + assertion).encode()).hexdigest(),
                "compile_exit": compiled.returncode, "run_exit": executed.returncode})
            print(f"PASS {name}: native result agrees with Lean ({expected})", flush=True)
        if args.report:
            version = subprocess.check_output([str(compiler), "--version"], env=env, text=True).strip()
            args.report.write_text(json.dumps({"compiler": version,
                "evidence": "Emitted program results checked against Lean acceptance expectations; not a compiler correctness proof",
                "cases": observations}, indent=2) + "\n")
    print(f"All {len(cases)} emitted exception programs agree with Cangjie 1.0.5.")


if __name__ == "__main__":
    main()
