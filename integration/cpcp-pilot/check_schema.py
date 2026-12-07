"""Independent Draft 2020-12 validation; run from repository root.
Requires Python jsonschema (pip install jsonschema). Not a physics verifier.
"""
import json
import sys
from pathlib import Path
from jsonschema import Draft202012Validator

ROOT = Path(__file__).resolve().parents[2]
SCHEMA = ROOT / "docs/interfaces/v0.1/schema.json"
FIXTURE = ROOT / "docs/interfaces/v0.1/C2.json"
REPORT = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).with_name("run.json")
read = lambda path: json.loads(path.read_text(encoding="utf-8-sig"))
schema = read(SCHEMA)
Draft202012Validator.check_schema(schema)
validator = Draft202012Validator(schema)
report = read(REPORT)
for label, value in [("source", read(FIXTURE)), ("generated", report["positive"]["exchange"])]:
    errors = sorted(validator.iter_errors(value), key=lambda e: str(list(e.absolute_path)))
    if errors:
        for error in errors:
            print(label, list(error.absolute_path), error.message, file=sys.stderr)
        raise SystemExit(1)
    print(label + ": Draft 2020-12 PASS")
if not report["pass"]:
    raise SystemExit("pilot report failed")
