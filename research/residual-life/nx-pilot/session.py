"""Home-session bookkeeping for NX-MECH-01; no solver or result parser bundled.

External Python 3.10+, standard library only. The native NX workflow is default.
F06 scanning is diagnostic triage, NOT vendor acceptance or a physical certificate.
"""
from __future__ import annotations

import argparse
import copy
from datetime import datetime, timezone
import hashlib
import json
import math
import os
from pathlib import Path
import re
import shutil
import stat
import subprocess
import sys
import uuid
import zipfile


ROOT = Path(__file__).resolve().parent
EXTENSIONS = {'.dat', '.bdf', '.f06', '.f04', '.log', '.op2', '.xdb', '.pch',
              '.out', '.err', '.txt', '.bat', '.cmd', '.json', '.md'}


def now():
    return datetime.now(timezone.utc).isoformat()


def read_json(path):
    return json.loads(Path(path).read_text(encoding='utf-8-sig'))


def linked_path(path):
    path = Path(path)
    if path.is_symlink() or (hasattr(path, 'is_junction') and path.is_junction()):
        return True
    try:
        # Python 3.10/3.11 have no Path.is_junction(). Reparse points must still
        # be rejected before traversing or writing a Windows job directory.
        attributes = getattr(path.lstat(), 'st_file_attributes', 0)
        return bool(attributes & getattr(stat, 'FILE_ATTRIBUTE_REPARSE_POINT', 0x400))
    except FileNotFoundError:
        return False


def write_json(path, data):
    path = Path(path)
    if linked_path(path):
        raise ValueError('Refusing to write metadata through a linked path: ' + path.name)
    serialized = json.dumps(data, ensure_ascii=False, indent=2, allow_nan=False) + '\n'
    temporary = path.with_name(path.name + '.' + uuid.uuid4().hex + '.tmp')
    try:
        with temporary.open('x', encoding='utf-8') as stream:
            stream.write(serialized)
        # Atomic replacement also avoids modifying another name of a hardlinked
        # previous metadata file. It does not follow a replaced target symlink.
        os.replace(temporary, path)
    finally:
        if temporary.exists():
            temporary.unlink()


def sha256(path):
    digest = hashlib.sha256()
    with Path(path).open('rb') as stream:
        for chunk in iter(lambda: stream.read(1024 * 1024), b''):
            digest.update(chunk)
    return digest.hexdigest()


def contained(root, path):
    root, path = Path(root).resolve(), Path(path)
    resolved = path.resolve()
    if not resolved.is_relative_to(root):
        raise ValueError(f'Path outside selected directory: {path.name}')
    # Reject links and Windows junctions even when their current target is inside.
    cursor = path.absolute()
    while cursor != root and cursor.is_relative_to(root):
        if linked_path(cursor):
            raise ValueError(f'Linked path is not accepted: {cursor.name}')
        cursor = cursor.parent
    return resolved


def inventory(profile_path):
    profile = read_json(profile_path)
    return {'status': 'INVENTORY_ONLY_NO_SOLVER_RUN', 'at_utc': now(),
            'python_version': sys.version.split()[0], 'platform': sys.platform,
            'profile': profile,
            'note': 'Declared software is not detected or license-verified here. '
                    'No environment variables or license files were collected.'}


def new_job(case, mesh, jobs_dir=None):
    folder = ROOT / ('generated' if mesh == 'base' else 'generated_refined')
    preflight = read_json(folder / 'preflight.json')
    entry = next((x for x in preflight['cases'] if x['name'] == case), None)
    if entry is None:
        raise ValueError('Case absent from generated preflight')
    deck = folder / (case + '.dat')
    for path, expected in [(deck, entry['deck_sha256']),
                           (ROOT / 'case.json', preflight['case_file_sha256']),
                           (ROOT / 'prepare.py', preflight['generator_sha256'])]:
        if sha256(path) != expected:
            raise ValueError(f'Package hash mismatch: {path.name}; regenerate or restore package')
    job_id = datetime.now(timezone.utc).strftime('%Y%m%dT%H%M%SZ') + '_' + case + '_' + mesh + '_' + uuid.uuid4().hex[:8]
    job = Path(jobs_dir or ROOT / 'jobs').resolve() / job_id
    (job / 'input').mkdir(parents=True, exist_ok=False)
    (job / 'solver').mkdir()
    frozen = {}
    sources = {f'input/{case}.dat': deck,
               'case.json': ROOT / 'case.json',
               'flat-acceptance.json': ROOT / 'flat-acceptance.json',
               'preflight.json': folder / 'preflight.json'}
    if (ROOT / 'RELEASE.json').is_file():
        sources['RELEASE.json'] = ROOT / 'RELEASE.json'
    for target, source in sources.items():
        shutil.copyfile(source, job / target)
        frozen[target] = sha256(job / target)
    observed = copy.deepcopy(read_json(ROOT / 'observed_metrics.template.json'))
    observed.update({'job_id': job_id, 'case': case, 'mesh': mesh})
    write_json(job / 'observed_metrics.json', observed)
    record = {'schema': 1, 'job_id': job_id, 'created_utc': now(), 'case': case,
              'mesh': mesh, 'source_deck': f'{folder.name}/{case}.dat',
              'input': f'input/{case}.dat', 'frozen_sha256': frozen,
              'status_at_creation': 'PREPARED_NOT_SOLVED'}
    write_json(job / 'job.json', record)
    (job / 'notes.md').write_text('# Session notes\n\nRecord actual NX/solver build, '
        'native launch command, model import comparison, warnings and reviewer decisions here.\n'
        'Do not include license files or keys.\n', encoding='utf-8')
    return {'status': 'PREPARED_NOT_SOLVED', 'job': str(job),
            'input': str(job / record['input']),
            'next': 'Import the frozen DAT into NX 11; perform the first Solve natively.'}


def integrity(job):
    job = Path(job).resolve()
    data = read_json(job / 'job.json')
    errors = []
    for relative, expected in data['frozen_sha256'].items():
        try:
            path = contained(job, job / relative)
            if not path.is_file() or sha256(path) != expected:
                errors.append(relative)
        except ValueError:
            errors.append(relative)
    return errors


def capture(job, source, stem):
    job, source = Path(job).resolve(), Path(source).resolve()
    contained(job, job / 'solver')
    if integrity(job):
        raise ValueError('Frozen input integrity failed; do not attach a new run')
    if (job / 'capture.json').exists() or (job / 'launch.json').exists():
        raise ValueError('Job already has a capture/launch; create a new job for another attempt')
    if not re.fullmatch(r'[A-Za-z0-9][A-Za-z0-9_. -]{0,120}', stem):
        raise ValueError('Stem must be a filename stem, without directory separators')
    if not source.is_dir() or source == (job / 'solver').resolve():
        raise ValueError('Choose the actual native NX output directory')
    chosen = []
    for path in sorted(source.iterdir()):
        if path.stem.casefold() == stem.casefold() and path.suffix.lower() in EXTENSIONS:
            actual = contained(source, path)
            if actual.is_file():
                chosen.append(actual)
    if not chosen:
        raise ValueError('No files match the explicit job stem and allowed extensions')
    if any((job / 'solver' / p.name).exists() for p in chosen):
        raise ValueError('Output already exists; use a fresh job')
    records = []
    for path in chosen:
        dest = job / 'solver' / path.name
        shutil.copyfile(path, dest)
        records.append({'path': str(dest.relative_to(job)).replace('\\', '/'),
                        'bytes': dest.stat().st_size, 'sha256': sha256(dest),
                        'source_mtime_utc': datetime.fromtimestamp(path.stat().st_mtime,
                                                                 timezone.utc).isoformat()})
    result = {'status': 'CAPTURED_NOT_VERIFIED', 'at_utc': now(),
              'source_directory': str(source), 'actual_job_stem': stem, 'files': records,
              'input_equivalence': 'Original DAT and native exported DAT require model comparison; '
                                   'byte differences alone neither prove nor disprove equivalence.'}
    write_json(job / 'capture.json', result)
    return result


def launch(job, profile_path):
    job = Path(job).resolve()
    contained(job, job / 'solver')
    profile = read_json(profile_path)
    direct = profile.get('direct_launch', {})
    if profile.get('launch_mode') != 'verified_direct_executable' or direct.get('verified_from_native_run') is not True:
        raise ValueError('Default is native NX. Direct launch needs a command verified from this installation.')
    if not isinstance(direct.get('command_source'), str) or not direct['command_source'].strip():
        raise ValueError('Record where the actual launch command was observed')
    template = direct.get('argv')
    if not isinstance(template, list) or not template or not all(isinstance(x, str) and x for x in template):
        raise ValueError('direct_launch.argv must be a nonempty argument list, not a shell command')
    executable = Path(template[0])
    if not executable.is_absolute() or not executable.is_file():
        raise ValueError('Use an existing absolute executable path from the actual installation')
    if executable.suffix.lower() in {'.bat', '.cmd', '.ps1', '.sh'}:
        raise ValueError('Shell wrappers are not executed by this helper; use native NX for this configuration')
    if os.name == 'nt' and executable.suffix.lower() != '.exe':
        raise ValueError('Windows direct launch requires an actual .exe; otherwise use native NX')
    if integrity(job) or (job / 'launch.json').exists() or (job / 'capture.json').exists():
        raise ValueError('Use a fresh job with unchanged frozen inputs for every attempt')
    if any((job / 'solver').iterdir()):
        raise ValueError('Solver output directory must be empty')
    record = read_json(job / 'job.json')
    target = job / 'solver' / (record['case'] + '.dat')
    shutil.copyfile(job / record['input'], target)
    replacements = {'{input}': str(target), '{input_name}': target.name,
                    '{stem}': target.stem, '{job_dir}': str(job / 'solver')}
    argv = []
    for item in template:
        for marker, value in replacements.items():
            item = item.replace(marker, value)
        argv.append(item)
    result = {'status': 'PROCESS_STARTING_NOT_SOLVER_ACCEPTANCE', 'started_utc': now(),
              'argv': argv, 'cwd': str(job / 'solver'), 'profile': profile,
              'submitted_input': 'solver/' + target.name,
              'submitted_input_sha256': sha256(target), 'returncode': None}
    write_json(job / 'launch.json', result)
    try:
        with (job / 'solver' / 'launcher.stdout.txt').open('wb') as stdout, \
             (job / 'solver' / 'launcher.stderr.txt').open('wb') as stderr:
            completed = subprocess.run(argv, cwd=job / 'solver', shell=False,
                                       stdout=stdout, stderr=stderr, check=False)
        result.update(returncode=completed.returncode, finished_utc=now(),
                      status='PROCESS_RETURNED_NOT_SOLVER_ACCEPTANCE')
    except (OSError, KeyboardInterrupt) as exc:
        result.update(status='PROCESS_INTERRUPTED_OR_START_FAILED', finished_utc=now(),
                      error=str(exc))
    write_json(job / 'launch.json', result)
    result['next'] = 'Inspect actual F06 and outputs; a zero exit code is not solver acceptance.'
    return result


def inspect_job(job):
    job = Path(job).resolve()
    contained(job, job / 'solver')
    contained(job, job / 'inspection.json')
    data = read_json(job / 'job.json')
    errors = integrity(job)
    capture_data = read_json(job / 'capture.json') if (job / 'capture.json').is_file() else None
    launch_data = read_json(job / 'launch.json') if (job / 'launch.json').is_file() else None
    stale, modified = [], []
    if capture_data:
        for item in capture_data['files']:
            path = contained(job, job / item['path'])
            if not path.is_file() or sha256(path) != item['sha256']:
                modified.append(item['path'])
            if item['source_mtime_utc'] < data['created_utc']:
                stale.append(item['path'])
    if launch_data:
        path = contained(job, job / launch_data['submitted_input'])
        if not path.is_file() or sha256(path) != launch_data['submitted_input_sha256']:
            modified.append(launch_data['submitted_input'])
    fatals, endings, warnings, version_lines = [], [], [], []
    f06_files = []
    for candidate in sorted((job / 'solver').iterdir()):
        if candidate.suffix.lower() != '.f06':
            continue
        path = contained(job, candidate)
        if not path.is_file():
            continue
        relative = str(path.relative_to(job)).replace('\\', '/')
        f06_files.append(relative)
        with path.open(encoding='latin-1', errors='replace') as stream:
            for line_number, line in enumerate(stream, 1):
                item = {'file': relative, 'line': line_number, 'text': line.strip()[:220]}
                if re.search(r'(?:USER|SYSTEM)\s+FATAL\s+MESSAGE|FATAL\s+ERROR|\*{3}\s*FATAL', line, re.I):
                    if len(fatals) < 30: fatals.append(item)
                if re.search(r'END\s+OF\s+JOB|NORMAL\s+TERMINATION', line, re.I):
                    if len(endings) < 10: endings.append(item)
                if re.search(r'AUTOSPC|SINGULARITY|WARNING', line, re.I):
                    if len(warnings) < 30: warnings.append(item)
                if re.search(r'NASTRAN|VERSION|BUILD', line, re.I) and len(version_lines) < 12:
                    version_lines.append(item)
    status = ('INTEGRITY_FAILURE' if errors or modified else
              'DIAGNOSTIC_FAILURE' if fatals else
              'PROCESS_FAILED' if launch_data and launch_data.get('returncode') not in (None, 0) else
              'COMPLETION_CANDIDATE_NEEDS_REVIEW' if endings else
              'UNKNOWN_INCOMPLETE_F06' if f06_files else 'UNKNOWN_NO_F06')
    result = {'status': status, 'at_utc': now(), 'solver_acceptance': 'NOT_AUTOMATICALLY_ESTABLISHED',
              'frozen_input_errors': errors, 'captured_or_submitted_file_changes': modified,
              'possible_stale_outputs': stale, 'f06_files': f06_files,
              'fatal_candidates': fatals, 'completion_candidates': endings,
              'warning_candidates': warnings, 'version_candidate_lines': version_lines,
              'process_returncode': launch_data.get('returncode') if launch_data else None,
              'review_required': ['Actual solver build and successful completion in the native logs',
                                  'Same model after native import/export; source and submitted deck comparison',
                                  'AUTOSPC: extra translational restraints require investigation; '
                                  'unused rotations in solid-only models are a separate case',
                                  'Output provenance/time and warning interpretation',
                                  'Flat analytic metrics, then damaged-case mesh sensitivity'],
              'physical_validation': 'NOT_ESTABLISHED', 'remaining_life': 'NOT_CALCULATED'}
    write_json(job / 'inspection.json', result)
    return result


def assess_flat(job, metrics_path):
    job = Path(job).resolve()
    contained(job, job / 'flat-assessment.json')
    record, observed = read_json(job / 'job.json'), read_json(metrics_path)
    if record['case'] != 'flat':
        raise ValueError('Flat acceptance is not applicable to a damaged case')
    inspection = inspect_job(job)
    policy = read_json(job / 'flat-acceptance.json')
    problems, comparisons = [], []
    observed_metrics = observed.get('metrics')
    if not isinstance(observed_metrics, dict):
        problems.append('metrics must be an object containing the observations')
        observed_metrics = {}
    if observed.get('job_id') != record['job_id'] or observed.get('case') != 'flat' or observed.get('mesh') != record['mesh']:
        problems.append('Observation job/case/mesh identity does not match')
    if not isinstance(observed.get('solver_version_observed'), str) or not observed['solver_version_observed'].strip():
        problems.append('Actual solver version has not been recorded')
    for name, criterion in policy['metrics'].items():
        metric = observed_metrics.get(name, {})
        if not isinstance(metric, dict):
            problems.append(f'{name}: expected a metric object')
            continue
        value = metric.get('value')
        if value is None and not criterion['required']:
            continue
        valid = isinstance(value, (int, float)) and not isinstance(value, bool) and math.isfinite(value)
        if not valid or metric.get('unit') != criterion['unit']:
            problems.append(f'{name}: missing/nonfinite value or incorrect unit')
            continue
        source = metric.get('source', {})
        if not isinstance(source, dict):
            problems.append(f'{name}: expected a source evidence object')
            continue
        try:
            relative = source.get('file')
            if not isinstance(relative, str) or not relative or Path(relative).is_absolute():
                raise ValueError('Source file must be relative to the job')
            source_file = contained(job, job / relative)
            if source_file.relative_to(job).parts[0] not in {'solver', 'provenance'}:
                raise ValueError('Observations must cite actual output/extraction evidence, not reference targets')
            if not source_file.is_file() or not source.get('location') or not source.get('method'):
                raise ValueError('Missing source file, location or method')
        except (ValueError, TypeError):
            problems.append(f'{name}: recorded source evidence is incomplete or outside job')
            continue
        source = dict(source, file=source_file.relative_to(job).as_posix())
        expected = criterion['expected']
        allowed = max(criterion['abs_tol'], criterion['rel_tol'] * abs(expected))
        comparisons.append({'metric': name, 'observed': value, 'expected': expected,
                            'unit': criterion['unit'], 'allowed_absolute_error': allowed,
                            'absolute_error': abs(value - expected),
                            'within_tolerance': abs(value - expected) <= allowed,
                            'source': source, 'source_sha256': sha256(source_file)})
    match = not problems and bool(comparisons) and all(x['within_tolerance'] for x in comparisons)
    result = {'status': 'NUMERIC_REFERENCE_MATCH' if match else
                       'NOT_READY' if problems else 'OUTSIDE_DECLARED_TOLERANCE',
              'at_utc': now(), 'job_id': record['job_id'], 'problems': problems,
              'comparisons': comparisons, 'inspection_status': inspection['status'],
              'overall_acceptance': 'REVIEW_REQUIRED',
              'meaning': 'Comparison of explicitly provided observations only. '
                         'No automatic F06/OP2 metric extraction, vendor acceptance, physical '
                         'validation, mesh-convergence proof or aircraft release.'}
    if inspection['status'] in {'INTEGRITY_FAILURE', 'DIAGNOSTIC_FAILURE', 'PROCESS_FAILED'}:
        result['overall_acceptance'] = 'BLOCKED_BY_RUN_EVIDENCE'
    write_json(job / 'flat-assessment.json', result)
    return result


def verify_assessment_dependencies(output, prefix, manifest):
    """Check the archived assessment, not a later copy on the live filesystem."""
    files = {item['path']: item for item in manifest['files']}
    if 'flat-assessment.json' not in files:
        return
    assessment = json.loads(output.read(prefix + 'flat-assessment.json'))
    if (not isinstance(assessment, dict) or assessment.get('job_id') != manifest['job_id']
            or not isinstance(assessment.get('comparisons'), list)):
        raise ValueError('Invalid or foreign flat assessment; preserve it and resolve before packing')
    for row in assessment['comparisons']:
        source = row.get('source') if isinstance(row, dict) else None
        relative = source.get('file') if isinstance(source, dict) else None
        if (not isinstance(relative, str) or not relative.startswith(('solver/', 'provenance/'))
                or relative not in files):
            raise ValueError('Assessment source missing or excluded from archive: ' + str(relative))
        if row.get('source_sha256') != files[relative]['sha256']:
            raise ValueError('Assessment source hash mismatch: ' + relative)


def pack(job):
    job = Path(job).resolve()
    inspection = inspect_job(job)
    selected = []
    top_level = {'job.json', 'case.json', 'flat-acceptance.json', 'preflight.json',
                 'RELEASE.json', 'observed_metrics.json', 'inspection.json',
                 'flat-assessment.json', 'capture.json', 'launch.json', 'inventory.json', 'notes.md'}
    for directory, directories, files in os.walk(job, followlinks=False):
        for name in directories:
            contained(job, Path(directory) / name)
        for name in files:
            path = contained(job, Path(directory) / name)
            relative = path.relative_to(job)
            if len(relative.parts) == 1:
                allowed = name in top_level
            else:
                allowed = relative.parts[0] in {'input', 'solver', 'provenance'} and path.suffix.lower() in EXTENSIONS
                allowed = allowed or (relative.parts[0] in {'solver', 'provenance'} and path.suffix.lower() == '.csv')
            if allowed and path.is_file():
                selected.append((path, relative.as_posix()))
    assessment_path = job / 'flat-assessment.json'
    if assessment_path.exists() and not assessment_path.is_file():
        raise ValueError('Flat assessment is not a regular file')
    archive = job.parent / (job.name + '_return_' + uuid.uuid4().hex[:8] + '.zip')
    temporary = archive.with_suffix('.zip.tmp')
    manifest = {'kind': 'HOME_SESSION_RETURN_NOT_CERTIFICATE', 'at_utc': now(),
                'job_id': read_json(job / 'job.json')['job_id'],
                'inspection_status': inspection['status'],
                'files': [{'path': rel, 'bytes': path.stat().st_size, 'sha256': sha256(path)}
                          for path, rel in selected]}
    prefix = job.name + '/'
    created = False
    try:
        with zipfile.ZipFile(temporary, 'x', zipfile.ZIP_DEFLATED) as output:
            created = True
            for path, relative in selected:
                output.write(path, prefix + relative)
            output.writestr(prefix + 'RETURN-MANIFEST.json',
                            json.dumps(manifest, ensure_ascii=False, indent=2, allow_nan=False) + '\n')
        # A native solver may still be writing. Check bytes before publishing,
        # then close every dependency of the assessment against those same bytes.
        with zipfile.ZipFile(temporary) as output:
            for item in manifest['files']:
                digest = hashlib.sha256()
                size = 0
                with output.open(prefix + item['path']) as stream:
                    for chunk in iter(lambda: stream.read(1024 * 1024), b''):
                        digest.update(chunk)
                        size += len(chunk)
                if size != item['bytes'] or digest.hexdigest() != item['sha256']:
                    raise ValueError('File changed while archiving; collect after completion')
            verify_assessment_dependencies(output, prefix, manifest)
        archive_sha256 = sha256(temporary)
        if archive.exists():
            raise FileExistsError('Return archive name already exists')
        os.replace(temporary, archive)
    finally:
        if created:
            temporary.unlink(missing_ok=True)
    return {'status': 'PACKED_WITH_DECLARED_STATUS', 'archive': str(archive),
            'sha256': archive_sha256, 'files': len(selected),
            'inspection_status': inspection['status']}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest='command', required=True)
    inv = sub.add_parser('inventory')
    inv.add_argument('--profile', type=Path, default=ROOT / 'machine-profile.json')
    create = sub.add_parser('new')
    create.add_argument('--case', choices=['flat', 'pit_h040', 'pit_h060'], required=True)
    create.add_argument('--mesh', choices=['base', 'refined'], default='base')
    for command in ['capture', 'inspect', 'assess-flat', 'pack', 'launch']:
        item = sub.add_parser(command)
        item.add_argument('--job', type=Path, required=True)
        if command == 'capture':
            item.add_argument('--from', dest='source', type=Path, required=True)
            item.add_argument('--stem', required=True)
        if command == 'assess-flat': item.add_argument('--metrics', type=Path, required=True)
        if command == 'launch': item.add_argument('--profile', type=Path, default=ROOT / 'machine-profile.json')
    args = parser.parse_args()
    try:
        if args.command == 'inventory': result = inventory(args.profile)
        elif args.command == 'new': result = new_job(args.case, args.mesh)
        elif args.command == 'capture': result = capture(args.job, args.source, args.stem)
        elif args.command == 'inspect': result = inspect_job(args.job)
        elif args.command == 'assess-flat': result = assess_flat(args.job, args.metrics)
        elif args.command == 'launch': result = launch(args.job, args.profile)
        else: result = pack(args.job)
        print(json.dumps(result, ensure_ascii=False, indent=2, allow_nan=False))
    except (ValueError, OSError, KeyError, StopIteration) as exc:
        print(json.dumps({'status': 'ERROR_NO_ACCEPTANCE', 'error': str(exc)}, ensure_ascii=False))
        return 2
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
