# Quantum Admissibility Rigidity (QAR)

Research snapshot v0.1.0, 12 December 2026. Stephan U. Breu / OpenAI GPT-6.2.

## Upload

Extract this ZIP into the root of a new repository. Include hidden `.github` files. Do not upload the ZIP itself as the only file. The repository uses Lean and Mathlib 4.36.0 with the archived SAP dependency lock. No extra Python dependencies are required.

- `QAR.lean`: 42 initial theorems, independent algebraic kernel.
- `QARTransfer.lean`: 5 initial theorems, direct SAP links and conditional rigidity consequences.
- `SAP.lean`: byte-identical published certificate, DOI 10.5281/zenodo.25014664. It is vendored as a frozen library, not modified. A first clean CI must compile it to import it; the independent SAP publication workflow is not triggered.
- `verify.py`: source integrity, baseline target retention, automatic audit of every top-level theorem/lemma in namespace QAR, generated `QARAudit.lean`, Lean build, JSON reports, strict standard-axiom whitelist. Keep new theorems at column one in namespace QAR or explicitly extend the inventory mechanism for new namespaces.
- `QAR_checks.py`: exact finite arithmetic regression examples; no proof of general results.
- `nanoda_audit.py`: fail-closed evaluation of independent checker output. A pretty-printer error prevents a green result even if kernel replay succeeds. This detects the prior diagnostic; it does not repair Nanoda itself.
- `.github/workflows/verify.yml`: automatic Lean/Python runs on push and pull request; manual trigger also available.
- `.github/workflows/nanoda-verification.yml`: manual only; exports all QAR targets and dependencies. Do not dispatch until ordinary CI is green and the known Nanoda diagnostic is resolved or assessed.

## Local commands

```sh
python3 QAR_checks.py
python3 verify.py --prepare-only
python3 verify.py
```

`verify.py` requires a working Lean/Lake installation with matching Mathlib. The CI archives `qar-report/` including source digests, target list, build log, dedicated axiom log, JSON reports and commit. The independent job additionally archives `nanoda-report/`. Full NDJSON export is not uploaded; its digest and size are recorded.

## Scope and state

The initial 47 QAR theorem declarations are proof candidates until CI passes. The central analytic bridge remains open: actual finite-gap meromorphic continuation, integral pole coefficients and determination up to constants. The current `PoleModel` hypotheses are explicit, not proven instantiations. No theorem in this snapshot establishes an unconditional physical no-go result. SAP is verified historically; the QAR CI does not establish the semantic correspondence of SAP or QAR with the full physical theory. Source hashes for evolving QAR files are recorded on each run, whereas the SAP source hash is strictly pinned. Baseline target names may not be silently removed.
