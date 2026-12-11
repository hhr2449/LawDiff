"""Run only the fixed first batch, from the repository root, into a new directory."""
import hashlib
import json
import os
import platform
import subprocess
import sys
import time
from datetime import datetime, timezone
from pathlib import Path

MATRIX = {
    "benefit-head": ("B0", "B1", "Bp", "M"),
    "benefit-head-change": ("B0", "B1", "Bp", "M"),
    "iit2018-two-bands": ("B0", "B1", "Bp", "M"),
    "iit2018-compact": ("B0", "B1"),
    "care-date-compact": ("B0", "B1"),
}
BINARY = ".lake/build/bin/lawdiff-eval"


def utc():
    return datetime.now(timezone.utc).isoformat()


def digest(path):
    with open(path, "rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def record_cell(case, method, command):
    started = utc()
    t0 = time.monotonic_ns()
    process = subprocess.run(command, capture_output=True, text=True)
    row = dict(input=case, method=method, command=command, started_utc=started,
               ended_utc=utc(), process_ns=time.monotonic_ns() - t0,
               exit_code=process.returncode, stdout=process.stdout, stderr=process.stderr)
    if process.returncode in (124, 137):
        # A bare SIGKILL does not by itself distinguish a resource kill from timeout.
        timed_out = process.returncode == 124 or row["process_ns"] >= 58_000_000_000
        row["status"] = "timeout" if timed_out else "killed"
    elif process.returncode != 0:
        row["status"] = "worker_error"
    else:
        try:
            m = json.loads(process.stdout)
            count = m["b0_generated_pairs"] if method == "B0" else m["pair_stats"]["emittedEntries"]
            if (m["input"], m["method"], count) != (case, method, m["raw_entries"]):
                raise ValueError("input, method or emitted-entry count mismatch")
            row["status"] = "complete" if m["simplified_entries"] else "complete_empty"
            row["metrics"] = m
        except (ValueError, KeyError, TypeError) as error:
            row.update(status="recorder_error", error=str(error))
    return row


def main(destination):
    revision = subprocess.check_output(["git", "rev-parse", "HEAD"], text=True).strip()
    subprocess.run(["git", "diff", "--quiet", "HEAD", "--"], check=True)
    fixtures = {case: digest(Path(".lake/evaluation-inputs") / f"{case}.json") for case in MATRIX}
    cpu = next(line.split(":", 1)[1].strip() for line in Path("/proc/cpuinfo").read_text().splitlines()
               if line.startswith("model name"))
    manifest = dict(source_revision=revision, toolchain=Path("lean-toolchain").read_text().strip(),
                    platform=platform.platform(), cpu=cpu, logical_cpus=os.cpu_count(),
                    lake_build_type="release (default)", binary_sha256=digest(BINARY),
                    fixture_sha256=fixtures, matrix=MATRIX, started_utc=utc(),
                    term_seconds=58, kill_grace_seconds=2, budget_seconds=1800, repetitions=1)
    destination.mkdir(parents=True, exist_ok=False)
    (destination / "manifest.json").write_text(json.dumps(manifest, indent=2) + "\n")
    deadline = time.monotonic() + 1800
    stop_reason = None
    with (destination / "runs.jsonl").open("x", buffering=1) as out:
        for case, methods in MATRIX.items():
            for method in methods:
                command = ["timeout", "-k", "2s", "58s", BINARY, case, method]
                if not stop_reason and deadline - time.monotonic() < 60:
                    stop_reason = "batch_budget"
                if stop_reason:
                    row = dict(input=case, method=method, command=command, status="not_started",
                               reason=stop_reason, exit_code=None)
                else:
                    row = record_cell(case, method, command)
                    if row["status"] in ("worker_error", "recorder_error"):
                        stop_reason = row["status"]
                print(json.dumps(row, ensure_ascii=False), file=out)
                print(case, method, row["status"], flush=True)
    return 1 if stop_reason else 0


if __name__ == "__main__":
    if len(sys.argv) != 2:
        sys.exit("usage: python3 scripts/run_evaluation.py results/NEW_BATCH")
    sys.exit(main(Path(sys.argv[1])))
