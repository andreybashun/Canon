"""Bookkeeping guard tests; every generated fixture is SYNTHETIC_NOT_CAE.

These tests do not invoke NX, Nastran, another solver, or the deck generator.
Synthetic output text exercises the session workflow only. It is never evidence
of vendor parsing, a mechanical solution, physical validation, or aircraft use.
Run with: python -m unittest -v test_session.py
"""
from __future__ import annotations

import copy
import hashlib
import json
from pathlib import Path
import shutil
import tempfile
import unittest
from unittest import mock
import zipfile

import session


FIXTURE = "SYNTHETIC_NOT_CAE"
PACKAGE = Path(__file__).resolve().parent


class SessionGuards(unittest.TestCase):
    def setUp(self):
        self.temporary = tempfile.TemporaryDirectory(prefix="canon_SYNTHETIC_NOT_CAE_")
        self.addCleanup(self.temporary.cleanup)
        self.root = Path(self.temporary.name)
        self.package = self.root / "fixture_package"
        self.package.mkdir()
        generated = self.package / "generated"
        generated.mkdir()
        session.write_json(self.package / "case.json", {"fixture": FIXTURE})
        (self.package / "prepare.py").write_text("# SYNTHETIC_NOT_CAE; never executed\n", encoding="utf-8")
        self.policy = session.read_json(PACKAGE / "flat-acceptance.json")
        self.policy["fixture"] = FIXTURE
        session.write_json(self.package / "flat-acceptance.json", self.policy)
        template = session.read_json(PACKAGE / "observed_metrics.template.json")
        template["fixture"] = FIXTURE
        session.write_json(self.package / "observed_metrics.template.json", template)
        deck = generated / "flat.dat"
        deck.write_text("$ SYNTHETIC_NOT_CAE; bookkeeping fixture, not a solver input\n", encoding="utf-8")
        session.write_json(generated / "preflight.json", {
            "fixture": FIXTURE,
            "case_file_sha256": session.sha256(self.package / "case.json"),
            "generator_sha256": session.sha256(self.package / "prepare.py"),
            "cases": [{"name": "flat", "deck_sha256": session.sha256(deck)}],
        })
        patched_root = mock.patch.object(session, "ROOT", self.package)
        patched_root.start()
        self.addCleanup(patched_root.stop)

    def job(self):
        return Path(session.new_job("flat", "base", self.root / "jobs")["job"])

    def output(self, job, text="END OF JOB\n"):
        target = job / "solver" / "flat.f06"
        target.write_text("NX NASTRAN VERSION SYNTHETIC_NOT_CAE\n" + text, encoding="ascii")
        return target

    def process_record(self, job, returncode=0):
        """Invent a process record, without running any executable."""
        target = job / "solver" / "flat.dat"
        shutil.copyfile(job / "input" / "flat.dat", target)
        session.write_json(job / "launch.json", {
            "fixture": FIXTURE,
            "status": "PROCESS_RETURNED_NOT_SOLVER_ACCEPTANCE",
            "returncode": returncode,
            "submitted_input": "solver/flat.dat",
            "submitted_input_sha256": session.sha256(target),
        })

    def observations(self, job, source="solver/flat.f06"):
        """Exact targets are copied ONLY to synthetic test observations."""
        data = session.read_json(job / "observed_metrics.json")
        data["fixture"] = FIXTURE
        data["solver_version_observed"] = FIXTURE
        for name, criterion in self.policy["metrics"].items():
            data["metrics"][name] = {
                "value": criterion["expected"] if criterion["required"] else None,
                "unit": criterion["unit"],
                "source": {"file": source, "location": "SYNTHETIC_NOT_CAE fixture row",
                           "method": "SYNTHETIC_NOT_CAE test construction"},
            }
        return data

    def assess(self, job, observed):
        path = job / "observed_metrics.json"
        # allow_nan deliberately permits adversarial nonstandard JSON input.
        # Production writer forbids it; the reader/assessment must reject it too.
        path.write_text(json.dumps(observed, allow_nan=True), encoding="utf-8")
        return session.assess_flat(job, path)

    def test_zero_process_exit_without_results_remains_unknown(self):
        job = self.job()
        self.process_record(job, returncode=0)
        result = session.inspect_job(job)
        self.assertEqual(result["process_returncode"], 0)
        self.assertEqual(result["status"], "UNKNOWN_NO_F06")
        self.assertEqual(result["solver_acceptance"], "NOT_AUTOMATICALLY_ESTABLISHED")
        self.assertEqual(result["remaining_life"], "NOT_CALCULATED")

    def test_fatal_diagnostic_overrides_zero_exit_and_completion_text(self):
        for fatal in ("USER FATAL MESSAGE 999", "SYSTEM FATAL MESSAGE 999", "*** FATAL ERROR"):
            with self.subTest(fatal=fatal):
                job = self.job()
                self.process_record(job, returncode=0)
                self.output(job, fatal + "\nEND OF JOB\n")
                inspected = session.inspect_job(job)
                self.assertEqual(inspected["status"], "DIAGNOSTIC_FAILURE")
                self.assertTrue(inspected["fatal_candidates"])
                assessed = self.assess(job, self.observations(job))
                self.assertEqual(assessed["overall_acceptance"], "BLOCKED_BY_RUN_EVIDENCE")

    def test_incomplete_f06_does_not_establish_completion(self):
        job = self.job()
        self.output(job, "DISPLACEMENT VECTOR\nUSER WARNING: SYNTHETIC_NOT_CAE\n")
        result = session.inspect_job(job)
        self.assertEqual(result["status"], "UNKNOWN_INCOMPLETE_F06")
        self.assertFalse(result["completion_candidates"])
        self.assertTrue(result["warning_candidates"])
        self.assertEqual(result["solver_acceptance"], "NOT_AUTOMATICALLY_ESTABLISHED")

    def test_changed_frozen_input_blocks_capture_and_acceptance(self):
        job = self.job()
        with (job / "input" / "flat.dat").open("a", encoding="utf-8") as stream:
            stream.write("$ SYNTHETIC_NOT_CAE changed after freeze\n")
        self.output(job)
        self.assertIn("input/flat.dat", session.integrity(job))
        self.assertEqual(session.inspect_job(job)["status"], "INTEGRITY_FAILURE")
        result = self.assess(job, self.observations(job))
        self.assertEqual(result["overall_acceptance"], "BLOCKED_BY_RUN_EVIDENCE")
        with self.assertRaises(ValueError):
            session.capture(job, self.root, "flat")

    def test_exact_numeric_reference_match_still_requires_review(self):
        job = self.job()
        source = self.output(job)
        result = self.assess(job, self.observations(job))
        self.assertEqual(result["status"], "NUMERIC_REFERENCE_MATCH")
        self.assertEqual(result["overall_acceptance"], "REVIEW_REQUIRED")
        self.assertEqual(result["inspection_status"], "COMPLETION_CANDIDATE_NEEDS_REVIEW")
        required_count = sum(v["required"] for v in self.policy["metrics"].values())
        self.assertEqual(len(result["comparisons"]), required_count)
        self.assertTrue(all(row["source_sha256"] == session.sha256(source)
                            for row in result["comparisons"]))

    def test_missing_nonfinite_boolean_and_wrong_unit_metrics_are_not_ready(self):
        job = self.job()
        self.output(job)
        valid = self.observations(job)
        for label, value in (("null", None), ("nan", float("nan")),
                             ("infinity", float("inf")), ("boolean", True),
                             ("string", "400")):
            with self.subTest(value=label):
                observed = copy.deepcopy(valid)
                observed["metrics"]["applied_force_x"]["value"] = value
                result = self.assess(job, observed)
                self.assertEqual(result["status"], "NOT_READY")
                self.assertTrue(result["problems"])
        for change in ("missing", "unit"):
            with self.subTest(change=change):
                observed = copy.deepcopy(valid)
                if change == "missing":
                    del observed["metrics"]["applied_force_x"]
                else:
                    observed["metrics"]["applied_force_x"]["unit"] = "kN"
                self.assertEqual(self.assess(job, observed)["status"], "NOT_READY")

    def test_reference_input_and_outside_files_cannot_supply_observations(self):
        job = self.job()
        self.output(job)
        (job.parent / "outside.log").write_text(FIXTURE, encoding="ascii")
        for source in ("flat-acceptance.json", "preflight.json", "input/flat.dat", "../outside.log"):
            with self.subTest(source=source):
                result = self.assess(job, self.observations(job, source))
                self.assertEqual(result["status"], "NOT_READY")
                self.assertTrue(result["problems"])

    def test_capture_uses_exact_stem_and_refuses_second_attempt(self):
        job = self.job()
        source = self.root / "native_SYNTHETIC_NOT_CAE"
        source.mkdir()
        wanted = {"flat.f06", "flat.op2", "flat.dat", "FLAT.log"}
        other = {"flat.retry.f06", "flat2.f06", "flat_old.op2", "flat.f06.tmp", "flat.key", "other.dat"}
        for name in wanted | other:
            (source / name).write_text(FIXTURE + "\n", encoding="ascii")
        result = session.capture(job, source, "flat")
        self.assertEqual(result["status"], "CAPTURED_NOT_VERIFIED")
        self.assertEqual({Path(row["path"]).name for row in result["files"]}, wanted)
        self.assertEqual({p.name for p in (job / "solver").iterdir()}, wanted)
        with self.assertRaises(ValueError):
            session.capture(job, source, "flat")

    def test_external_symlink_files_and_directories_cannot_be_packed_or_captured(self):
        outside = self.root / "outside_SYNTHETIC_NOT_CAE"
        outside.mkdir()
        secret = outside / "secret.log"
        secret.write_text(FIXTURE, encoding="ascii")
        for directory_link in (False, True):
            with self.subTest(directory_link=directory_link):
                job = self.job()
                link = job / "solver" / ("linked_directory" if directory_link else "linked.log")
                try:
                    link.symlink_to(outside if directory_link else secret,
                                    target_is_directory=directory_link)
                except (OSError, NotImplementedError) as exc:
                    self.skipTest(f"OS does not permit fixture symlinks: {exc}")
                with self.assertRaises(ValueError):
                    session.pack(job)
                self.assertFalse(list(job.parent.glob(job.name + "_return_*.zip")))
        # pack inspects before gathering archive paths. Its diagnostic write
        # must not follow a pre-existing metadata link and overwrite outside data.
        job = self.job()
        original = secret.read_bytes()
        (job / "inspection.json").symlink_to(secret)
        with self.assertRaises(ValueError):
            session.pack(job)
        self.assertEqual(secret.read_bytes(), original)
        job = self.job()
        source = self.root / "capture_link_SYNTHETIC_NOT_CAE"
        source.mkdir()
        (source / "flat.log").symlink_to(secret)
        with self.assertRaises(ValueError):
            session.capture(job, source, "flat")
        self.assertFalse((job / "capture.json").exists())
        self.assertFalse(list((job / "solver").iterdir()))

    def test_junction_metadata_is_rejected_even_with_an_inside_target(self):
        job = self.job()
        junction = job / "solver" / "synthetic_junction"
        junction.mkdir()
        # Simulate Path.is_junction metadata, including on Python versions/OSes
        # without that API. This is not a native Windows junction validation.
        with mock.patch.object(Path, "is_junction", lambda path: path == junction, create=True):
            with self.assertRaises(ValueError):
                session.pack(job)

    def test_return_archive_whitelist_hashes_and_unknown_status_are_explicit(self):
        job = self.job()
        self.output(job, "SYNTHETIC_NOT_CAE incomplete output\n")
        (job / "solver" / "flat.op2").write_bytes(b"SYNTHETIC_NOT_CAE binary fixture\0")
        (job / "solver" / "private.lic").write_text(FIXTURE, encoding="ascii")
        session.write_json(job / "unlisted.json", {"fixture": FIXTURE})
        packed = session.pack(job)
        self.assertEqual(packed["inspection_status"], "UNKNOWN_INCOMPLETE_F06")
        self.assertEqual(packed["sha256"], session.sha256(packed["archive"]))
        with zipfile.ZipFile(packed["archive"]) as archive:
            prefix = job.name + "/"
            names = set(archive.namelist())
            manifest = json.loads(archive.read(prefix + "RETURN-MANIFEST.json"))
            self.assertEqual(manifest["kind"], "HOME_SESSION_RETURN_NOT_CERTIFICATE")
            self.assertEqual(manifest["inspection_status"], "UNKNOWN_INCOMPLETE_F06")
            self.assertIn(prefix + "solver/flat.op2", names)
            self.assertNotIn(prefix + "solver/private.lic", names)
            self.assertNotIn(prefix + "unlisted.json", names)
            for item in manifest["files"]:
                contents = archive.read(prefix + item["path"])
                self.assertEqual(len(contents), item["bytes"])
                self.assertEqual(hashlib.sha256(contents).hexdigest(), item["sha256"])

    def test_pack_preserves_csv_assessment_dependency(self):
        job = self.job()
        self.output(job)
        source = job / "provenance" / "nested" / "extracted.CSV"
        source.parent.mkdir(parents=True)
        source.write_text(FIXTURE + "\n", encoding="ascii")
        relative = source.relative_to(job).as_posix()
        assessed = self.assess(job, self.observations(job, relative))
        self.assertEqual(assessed["status"], "NUMERIC_REFERENCE_MATCH")
        self.assertEqual(assessed["overall_acceptance"], "REVIEW_REQUIRED")
        packed = session.pack(job)
        with zipfile.ZipFile(packed["archive"]) as archive:
            prefix = job.name + "/"
            manifest = json.loads(archive.read(prefix + "RETURN-MANIFEST.json"))
            assessment = json.loads(archive.read(prefix + "flat-assessment.json"))
            files = {item["path"]: item for item in manifest["files"]}
            for row in assessment["comparisons"]:
                path = row["source"]["file"]
                self.assertEqual(path, relative)
                self.assertEqual(row["source_sha256"], files[path]["sha256"])
                self.assertEqual(row["source_sha256"],
                                 hashlib.sha256(archive.read(prefix + path)).hexdigest())

    def test_pack_refuses_missing_changed_or_unlisted_assessment_source(self):
        for kind in ("missing", "changed", "unlisted"):
            with self.subTest(kind=kind):
                job = self.job()
                source = self.output(job)
                if kind == "unlisted":
                    source = job / "solver" / "private.lic"
                    source.write_text(FIXTURE, encoding="ascii")
                assessed = self.assess(job, self.observations(job, source.relative_to(job).as_posix()))
                self.assertEqual(assessed["status"], "NUMERIC_REFERENCE_MATCH")
                if kind == "missing":
                    source.unlink()
                elif kind == "changed":
                    source.write_text(FIXTURE + " changed after assessment\n", encoding="ascii")
                with self.assertRaises(ValueError):
                    session.pack(job)
                self.assertFalse(list(job.parent.glob(job.name + "_return_*")))
                self.assertTrue((job / "flat-assessment.json").is_file())

    def test_pack_checks_partial_assessment_dependencies_too(self):
        job = self.job()
        source = self.output(job)
        observed = self.observations(job)
        observed["metrics"]["reaction_force_x"]["value"] = None
        assessed = self.assess(job, observed)
        self.assertEqual(assessed["status"], "NOT_READY")
        self.assertTrue(assessed["comparisons"])
        source.unlink()
        with self.assertRaises(ValueError):
            session.pack(job)
        self.assertFalse(list(job.parent.glob(job.name + "_return_*")))

    def test_pack_refuses_malformed_or_foreign_assessment(self):
        for kind in ("foreign", "malformed", "hash", "reference_input"):
            with self.subTest(kind=kind):
                job = self.job()
                self.output(job)
                assessed = self.assess(job, self.observations(job))
                if kind == "foreign":
                    assessed["job_id"] = "other_job"
                elif kind == "malformed":
                    assessed["comparisons"] = None
                elif kind == "hash":
                    assessed["comparisons"][0]["source_sha256"] = "0" * 64
                else:
                    row = assessed["comparisons"][0]
                    row["source"]["file"] = "input/flat.dat"
                    row["source_sha256"] = session.sha256(job / "input" / "flat.dat")
                session.write_json(job / "flat-assessment.json", assessed)
                with self.assertRaises(ValueError):
                    session.pack(job)
                self.assertFalse(list(job.parent.glob(job.name + "_return_*")))

    def test_pack_rejects_assessment_change_during_archive_and_cleans_up(self):
        job = self.job()
        self.output(job)
        assessed = self.assess(job, self.observations(job))
        write = zipfile.ZipFile.write

        def change_then_write(archive, filename, *args, **kwargs):
            if Path(filename).name == "flat-assessment.json":
                assessed["comparisons"][0]["source_sha256"] = "0" * 64
                session.write_json(filename, assessed)
            return write(archive, filename, *args, **kwargs)

        with mock.patch.object(zipfile.ZipFile, "write", change_then_write):
            with self.assertRaises(ValueError):
                session.pack(job)
        self.assertFalse(list(job.parent.glob(job.name + "_return_*")))

    def test_pack_normalizes_assessed_source_path(self):
        job = self.job()
        self.output(job)
        assessed = self.assess(job, self.observations(job, "solver/./flat.f06"))
        self.assertEqual(assessed["status"], "NUMERIC_REFERENCE_MATCH")
        self.assertTrue(all(row["source"]["file"] == "solver/flat.f06"
                            for row in assessed["comparisons"]))
        self.assertEqual(session.pack(job)["status"], "PACKED_WITH_DECLARED_STATUS")

    def test_wrong_reaction_sign_fails_the_declared_numeric_criterion(self):
        job = self.job()
        self.output(job)
        observed = self.observations(job)
        observed["metrics"]["reaction_force_x"]["value"] = 400.0
        result = self.assess(job, observed)
        self.assertEqual(result["status"], "OUTSIDE_DECLARED_TOLERANCE")
        failed = [row["metric"] for row in result["comparisons"] if not row["within_tolerance"]]
        self.assertEqual(failed, ["reaction_force_x"])
        self.assertNotEqual(result["overall_acceptance"], "PASS")


if __name__ == "__main__":
    unittest.main()
