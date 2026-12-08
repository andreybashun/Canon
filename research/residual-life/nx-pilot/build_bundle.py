"""Build the home-session ZIP from checked sources and generated decks.

Does not run a CAE solver. Supply the verified source commit after publication.
"""
import argparse
from datetime import datetime, timezone
import hashlib
import json
from pathlib import Path
import re
import zipfile


ROOT = Path(__file__).resolve().parent
SOURCE_FILES = [
    'README.md', 'SESSION.md', 'SESSION-PROMPT.md', 'COMSOL-OPTION.md', 'FIVE-SESSION-PLAN.md',
    'case.json', 'prepare.py', 'session.py', 'test_session.py', 'build_bundle.py',
    'machine-profile.json', 'machine-profile.template.json', 'flat-acceptance.json',
    'observed_metrics.template.json', 'verification.json', 'session_tools_verification.json',
    'check_optional_matlab.m', '.gitignore',
]


def digest(data):
    return hashlib.sha256(data).hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--commit', required=True)
    parser.add_argument('--parent-commit', required=True)
    parser.add_argument('--out', type=Path, required=True)
    parser.add_argument('--contract', type=Path,
                        default=(ROOT / 'RESIDUAL-LIFE-CONTRACT.md' if (ROOT / 'RESIDUAL-LIFE-CONTRACT.md').is_file()
                                 else ROOT.parents[2] / 'docs' / 'RESIDUAL-LIFE-CONTRACT.md'))
    args = parser.parse_args()
    if not re.fullmatch('[0-9a-f]{40}', args.commit):
        parser.error('--commit must be the verified 40-character source SHA')
    if not re.fullmatch('[0-9a-f]{40}', args.parent_commit):
        parser.error('--parent-commit must be the verified 40-character parent SHA')
    files = {name: (ROOT / name).read_bytes() for name in SOURCE_FILES}
    files['RESIDUAL-LIFE-CONTRACT.md'] = args.contract.read_bytes()
    helper_report = json.loads(files['session_tools_verification.json'])
    if helper_report['status'] != 'PASS':
        raise ValueError('Session helper checks have not passed')
    for name, expected in helper_report['sha256'].items():
        if digest(files[name]) != expected:
            raise ValueError('Helper verification report is stale for ' + name)
    for directory in ['generated', 'generated_refined']:
        report_path = ROOT / directory / 'preflight.json'
        report = json.loads(report_path.read_text(encoding='utf-8'))
        if report['case_file_sha256'] != digest(files['case.json']):
            raise ValueError('Case hash differs from generated preflight')
        if report['generator_sha256'] != digest(files['prepare.py']):
            raise ValueError('Generator hash differs from generated preflight')
        files[directory + '/preflight.json'] = report_path.read_bytes()
        for case in report['cases']:
            name = directory + '/' + case['name'] + '.dat'
            files[name] = (ROOT / name).read_bytes()
            if digest(files[name]) != case['deck_sha256']:
                raise ValueError('Deck hash mismatch: ' + name)
    release = {
        'name': 'Canon Home Session NX11', 'date': '2026-12-08',
        'source_repository': 'andreybashun/Canon', 'source_branch': 'research/residual-life',
        'source_commit': args.commit,
        'source_url': 'https://github.com/andreybashun/Canon/tree/' + args.commit + '/research/residual-life/nx-pilot',
        'parent_commit': args.parent_commit,
        'session_policy': {'maximum_home_sessions': 5, 'primary_operator': 'owner',
                           'Codex': 'backup_on_owner_request', 'manual_hours_per_session_max': 6,
                           'total_hours_per_session_with_automation_max': 12,
                           'total_manual_hours_max': 30, 'total_PC_window_hours_max': 60,
                           'priority': 'branch_03', 'Lean': 'idle_PC_only_without_delaying_03',
                           'automation_readiness': 'NOT_VERIFIED_ON_HOME_INSTALLATION'},
        'canon_baseline_sha': '0e2e9704fbd0d3721ac4ae45f6e2a9dd7d4047ab',
        'ss_baseline_sha': 'fa15398e6e89bf8b908924d2e1e5023a0f923776',
        'built_utc': datetime.now(timezone.utc).isoformat(),
        'status': 'HOME_SESSION_PREPARED_NO_INDUSTRIAL_SOLVER_RUN',
        'checks': 'Geometry/load preflight, unchanged deck bytes, and synthetic helper tests only',
        'not_run': ['NX Nastran', 'COMSOL', 'MATLAB', 'Abaqus', 'Ansys',
                    'coupled evolution', 'Monte Carlo', 'remaining-life calculation'],
        'files_excluding_this_release': [
            {'path': name, 'bytes': len(data), 'sha256': digest(data)}
            for name, data in sorted(files.items())],
        'reproduction': 'Run prepare.py for both mesh levels, then build_bundle.py with the verified source commit and parent commit. '
                        'These arguments record provenance; verify them against the repository before release.'
    }
    files['RELEASE.json'] = (json.dumps(release, ensure_ascii=False, indent=2) + '\n').encode('utf-8')
    args.out.parent.mkdir(parents=True, exist_ok=True)
    with zipfile.ZipFile(args.out, 'x', zipfile.ZIP_DEFLATED) as archive:
        for name, data in sorted(files.items()):
            archive.writestr('Canon_Home_Session_NX11/' + name, data)
    # Publication checks the completed archive, not just the input manifest.
    with zipfile.ZipFile(args.out) as archive:
        if archive.testzip() is not None:
            raise ValueError('Archive integrity check failed')
        for name, data in files.items():
            if digest(archive.read('Canon_Home_Session_NX11/' + name)) != digest(data):
                raise ValueError('Archived bytes differ: ' + name)
    print(json.dumps({'archive': str(args.out.resolve()), 'bytes': args.out.stat().st_size,
                      'sha256': digest(args.out.read_bytes()), 'files': len(files),
                      'source_commit': args.commit, 'solver_status': 'NOT_RUN'}))


if __name__ == '__main__':
    main()
