"""Reproduce the reviewed archive dependency gap on SYNTHETIC_NOT_CAE data.

Usage: python 01-03-prerun-archive-probe.py --package /path/to/nx-pilot
Requires session.py and test_session.py from the reviewed 03 package.
No CAE or Lean process is started. Printed statuses are observations, not acceptance.
"""
import argparse
import json
from pathlib import Path
import sys
import zipfile


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--package", required=True, type=Path)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    package = args.package.resolve()
    if not all((package / name).is_file() for name in ("session.py", "test_session.py")):
        parser.error("--package must contain the reviewed session.py and test_session.py")
    sys.path.insert(0, str(package))
    import session
    from test_session import SessionGuards, FIXTURE

    fixture = SessionGuards("test_exact_numeric_reference_match_still_requires_review")
    fixture.setUp()
    try:
        job = fixture.job()
        fixture.output(job)
        relative_source = "provenance/extracted.csv"
        evidence = job / relative_source
        evidence.parent.mkdir()
        evidence.write_text("status\n" + FIXTURE + "\n", encoding="ascii")
        observed = fixture.observations(job, source=relative_source)
        assessed = fixture.assess(job, observed)
        packed = session.pack(job)
        with zipfile.ZipFile(packed["archive"]) as archive:
            names = archive.namelist()
            manifest = json.loads(archive.read(job.name + "/RETURN-MANIFEST.json"))
        comparisons = assessed["comparisons"]
        result = {
            "scope": FIXTURE,
            "solver": "NOT_RUN",
            "assessment_status": assessed["status"],
            "overall_acceptance": assessed["overall_acceptance"],
            "source_evidence_accepted": bool(comparisons) and all(
                row["source"]["file"] == relative_source for row in comparisons
            ),
            "pack_status": packed["status"],
            "cited_evidence_present_in_archive": job.name + "/" + relative_source in names,
            "cited_evidence_present_in_manifest": any(
                item["path"] == relative_source for item in manifest["files"]
            ),
            "archive_contains_assessment": job.name + "/flat-assessment.json" in names,
        }
        text = json.dumps(result, indent=2) + "\n"
        if args.output:
            args.output.write_text(text, encoding="utf-8")
        print(text, end="")
    finally:
        fixture.doCleanups()


if __name__ == "__main__":
    main()
