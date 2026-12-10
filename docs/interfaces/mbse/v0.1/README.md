# MBSE v0.1 — T-COR-01 (02 → 01)

Mode 1, candidate SysML 2.0 and KerML 1.0. Base 02 f82b1210bdbccd0ee227e0426697b8adad7d5387. Sources and owners: traceability.json (immutable Git commit/path/blob SHA). No edits to C2/C3/S3/intervention/ENGINEER_CONTEXT, matrix or mathematical core. The model is a limited structural and behavioral description, not an executable process. Open guard execution, joint coverage, trusted review, atomic G4, full as-of, all PO/HIST and Mode 2 remain OPEN.

Files: CanonMBSE.sysml — engineering structure, typed ports, requirements, two gates and independent recording, D1/D2/C1/I1 and three knowledge cuts; CanonKernel.kerml — minimal typed projection; traceability.json — requirement to model/transition/claim/evidence/result/owner mapping (full R/H-R preserved, PO/HIST via immutable sources); checks.json — actual author-side content controls; control.mjs — reproduce those controls with source JSONs from fixed repository paths. Projection does not assert equivalence; no satisfy claims or certification. Unspecified optional features are UNKNOWN in this profile, not zero or verified absence. The full data records, identities, versions, evidence graph and exact obligations remain in accepted JSONs; the MBSE view does not duplicate them. ExternalReturn branches are specified textually, not executed. Gate Q_hist and gate Q_admit remain distinct. Future vertical mapping OPEN; no MCDP/fleet computation.

Language references: OMG SysML 2.0 https://www.omg.org/spec/SysML/2.0 and KerML 1.0 https://www.omg.org/spec/KerML/1.0 ; public textual grammar https://github.com/Systems-Modeling/SysML-v2-Release/tree/master/bnf (reference for notation, not pinned conformance test). Spec42 https://elan8.github.io/spec42/guide/getting-started.html ; installed extension reported by owner: elan8.spec42@0.65.0. Need record actual executable/library version, parse, type and link diagnostics. Author-side JS checks are not SysML/KerML parsing. Language status BLOCKED_ENVIRONMENT in author execution, pending local PC report; API, qualification and full language conformance OPEN. Spec42 support is partial; check positive and negative controls and record remaining diagnostics.

## Local validation (Windows, VS Code)
From C:\Canon, fetch without switching or editing your working tree:
```powershell
git fetch origin architecture/interfaces
git worktree add --detach C:\Canon-MBSE origin/architecture/interfaces
code.cmd -n C:\Canon-MBSE\docs\interfaces\mbse\v0.1
```
Open both model files, Ctrl+Shift+M (Problems). Prefer executable CLI for saved diagnostics. Discover extension binary:
```powershell
$ext = Get-ChildItem "$env:USERPROFILE\.vscode\extensions" -Directory -Filter "elan8.spec42-0.65.0*"
Get-ChildItem $ext.FullName -Recurse -File -Filter "spec42.exe" | Select-Object -ExpandProperty FullName
```
If the CLI is present use its full path, record --version, doctor --format json, check model directory --format json, exit code. If absent use matching release CLI from https://github.com/elan8/spec42/releases and record version; do not assume the LSP executable is the CLI. Do not change PATH. Report diagnostics for both .sysml and .kerml. Verify support for reference resolution and typing with temporary negative copies (unknown type, wrong reference) outside the canonical worktree; do not commit negative copies. Compare library revision with B-7; differences remain explicitly OPEN. For content check from root: node docs/interfaces/mbse/v0.1/control.mjs . (read source profiles from checkout). Do not run Lean or physical jobs.

Acceptance 01: only after examining actual language reports or recording precise tool deficit. No claim of actual physical validation. No new home calculation session.
