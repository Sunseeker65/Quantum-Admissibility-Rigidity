#!/usr/bin/env python3
"""Incremental QAR verification; canonical QAR.lean remains the sole source.

Uses the existing verify.py for inventory, source integrity and the complete
axiom audit. The split is enabled only at a reviewed boundary, byte-exact after CRLF-to-LF normalization.
Generated Lean modules and Lake config changes are local to the CI process.
"""
from __future__ import annotations

import argparse
from contextlib import contextmanager
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parent
REPORT = ROOT / 'qar-report'
QAR = ROOT / 'QAR.lean'
CORE = ROOT / 'QARCore.lean'
LAKE = ROOT / 'lakefile.toml'
MARKER = b'/-! A29. Direct meromorphic spectral rigidity.'
# Prefix of A29.1: A28.1 proof content, plus the documented comment cleanup
# and two tactic-wrapper edits. The prefix is rebuilt the first time.
PREFIX_SHA256 = '8560e95d11c1152bdd32c2e20ae14fed5351d7c6578e44f32f620054ff6b4c83'
CORE_TARGETS = 3766  # Five QARTransfer targets are outside QAR.lean.
ACTIVE_HEADER = (b'module\n\npublic import Mathlib\npublic import SAP\n'
                 b'public import QARCore\n\n@[expose] public section\n\nnamespace QAR\n\n')
LIBRARY = b'\n[[lean_lib]]\nname = "QARCore"\n'


def sha(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def fingerprint(parts: list[tuple[str, bytes]]) -> str:
    h = hashlib.sha256()
    for name, data in parts:
        h.update(name.encode() + b'\0' + len(data).to_bytes(8, 'big') + data)
    return h.hexdigest()


def output(name: str, value: str) -> None:
    if os.environ.get('GITHUB_OUTPUT'):
        with open(os.environ['GITHUB_OUTPUT'], 'a', encoding='utf-8') as f:
            f.write(f'{name}={value}\n')
    print(f'QAR cache: {name}={value}', flush=True)


def split_source(source: bytes):
    """Return generated core/active bytes or a reason for a safe full build."""
    source = source.replace(b'\r\n', b'\n')
    if source.count(MARKER) != 1:
        return None, 'A29 boundary missing or ambiguous'
    prefix, suffix = source.split(MARKER, 1)
    actual = sha(prefix)
    if actual != PREFIX_SHA256:
        return None, (f'reviewed Core prefix changed; monolithic verification required '
                      f'(normalized SHA-256={actual}, expected={PREFIX_SHA256}, '
                      f'prefix bytes={len(prefix)})')
    if not source.rstrip().endswith(b'end QAR'):
        return None, 'unexpected final namespace boundary'
    # Preserve the original line numbers in active diagnostics.
    padding = prefix.count(b'\n') - ACTIVE_HEADER.count(b'\n')
    if padding < 0:
        return None, 'invalid line offset'
    core = prefix + b'end QAR\n'
    active = ACTIVE_HEADER + b'\n' * padding + MARKER + suffix
    return (core, active), 'reviewed A29 boundary'


def inventory(code: bytes, uncomment) -> list[str]:
    return re.findall(r'^(?:(?:public|protected|noncomputable)\s+)*'
                      r'(?:theorem|lemma)\s+([^\s:{(]+)',
                      uncomment(code.replace(b'\r\n', b'\n').decode('utf-8')), re.M)


def check_inventory(source, core, active, uncomment):
    original = inventory(source, uncomment)
    c, a = inventory(core, uncomment), inventory(active, uncomment)
    if len(c) != CORE_TARGETS or c + a != original:
        raise RuntimeError('Core/Active theorem inventory differs from canonical QAR.lean')
    if len(original) != len(set(original)):
        raise RuntimeError('Duplicate QAR target names')
    return len(c), len(a)


def plan(full: bool):
    source = QAR.read_bytes()
    split, reason = split_source(source)
    if full:
        split, reason = None, 'manual monolithic verification requested'
    config = LAKE.read_bytes()
    if CORE.exists() or re.search(rb'(?m)^\s*name\s*=\s*"QARCore"', config):
        raise RuntimeError('QARCore is reserved for generated CI files')
    # Cache keys include exact dependency lock, SAP, config, verifier and script.
    # No restore-prefix matching is permitted in the workflow.
    inputs = [(name, (ROOT / name).read_bytes()) for name in (
        'lean-toolchain', 'lake-manifest.json', 'verification-manifest.json',
        'SAP.lean', 'verify.py', 'qar_cache.py')]
    # Include effective Lake configuration, since the split adds a library.
    effective = config + LIBRARY if split else config
    base = fingerprint(inputs + [('effective-lakefile', effective),
                                 ('image', os.environ.get('ImageOS', '').encode())])
    corekey = fingerprint([('base', base.encode()), ('core', split[0])]) if split else ''
    return source, config, split, reason, base, corekey


@contextmanager
def staged(source, config, split):
    if split is None:
        yield
        return
    core, active = split
    if CORE.exists():
        raise RuntimeError('Refusing to overwrite an existing QARCore.lean')
    try:
        CORE.write_bytes(core)
        QAR.write_bytes(active)
        LAKE.write_bytes(config + LIBRARY)
        yield
    finally:
        QAR.write_bytes(source)
        LAKE.write_bytes(config)
        CORE.unlink(missing_ok=True)


def execute(full: bool) -> int:
    import verify  # Existing repository audit implementation, unchanged.
    REPORT.mkdir(exist_ok=True)
    output('sap_ready', 'false')
    output('core_ready', 'false')
    start = time.monotonic()
    info = {'mode': 'not-started', 'timings_seconds': {}}
    try:
        # This always runs on the original, unsplit source and pins SAP.
        m, targets = verify.prepare()
        source, config, split, reason, sapkey, corekey = plan(full)
        info.update(mode='split' if split else 'monolithic', reason=reason,
                    sap_key=sapkey, core_key=corekey, expected=len(targets))
        if split:
            nc, na = check_inventory(source, *split, verify.uncomment)
            info.update(core_targets=nc, active_targets=na)
            print(f'Core: {nc}, Active: {na}, other targets: {len(targets)-nc-na}', flush=True)
        print(f'QAR build mode: {info["mode"]} ({reason})', flush=True)

        def run(cmd, filename, label):
            t = time.monotonic()
            rc = verify.run_log(cmd, filename)
            info['timings_seconds'][label] = round(time.monotonic()-t, 2)
            return rc

        fallback = False
        with staged(source, config, split):
            rc = run(['lake', 'build', 'SAP'], 'sap-build.log', 'SAP')
            if rc:
                raise RuntimeError(f'SAP build failed: {rc}')
            output('sap_ready', 'true')
            if split:
                rc = run(['lake', 'build', 'QARCore'], 'core-build.log', 'Core')
                if rc:
                    fallback = True
                    print('Core build failed; retrying canonical monolithic verification.', flush=True)
                else:
                    output('core_ready', 'true')
            if not fallback:
                rc = run(['lake', 'build', 'QARTransfer'], 'build.log', 'Active' if split else 'QAR')
                if rc:
                    if split:
                        print('Active build failed. Use workflow_dispatch/full_rebuild to check the original module if needed.', flush=True)
                    raise RuntimeError(f'Lake build failed: {rc}')
                rc = run(['lake', 'env', 'lean', 'QARAudit.lean'], 'axioms.log', 'Audit')
                result = verify.audit(REPORT/'axioms.log', targets, m['permitted_axioms'])
                result['exit_code'] = rc
                result['green'] &= rc == 0
                verify.write('lean-report.json', result)
                print(f"QAR: {result['accepted']}/{result['expected']} reports; green={result['green']}", flush=True)
                return 0 if result['green'] else 1

        # Only a failed Core build triggers automatic fallback. The original
        # source and Lake config are restored before invoking the usual verifier.
        info['mode'] = 'monolithic-fallback'
        # SAP was already built under the split config; do not save it under
        # that key after a possibly different monolithic build overwrites it.
        output('sap_ready', 'false')
        t = time.monotonic()
        rc = subprocess.call([sys.executable, str(ROOT/'verify.py')], cwd=ROOT)
        info['timings_seconds']['Fallback'] = round(time.monotonic()-t, 2)
        return rc
    except Exception as exc:
        verify.write('lean-report.json', {'green': False, 'error': str(exc)})
        print(str(exc), file=sys.stderr, flush=True)
        return 1
    finally:
        info['timings_seconds']['Total'] = round(time.monotonic()-start, 2)
        (REPORT/'cache-report.json').write_text(json.dumps(info, indent=2)+'\n', encoding='utf-8')
        print('QAR cache summary: ' + json.dumps(info), flush=True)


def check_checkout() -> None:
    """Detect content changes against HEAD without Git's CRLF false positives.

    A web upload can create a CRLF blob even under text eol=lf. Accept only
    identical bytes or the explicitly allowed CRLF/LF normalization. The
    original source-manifest still pins exact working-tree bytes for the audit.
    """
    def git(*args):
        return subprocess.check_output(['git', *args], cwd=ROOT)
    subprocess.run(['git', 'diff', '--cached', '--quiet', 'HEAD', '--'], cwd=ROOT, check=True)
    if git('diff', '--summary', 'HEAD', '--').strip():
        raise RuntimeError('Tracked file mode, type, or existence changed')
    paths = git('diff', '--name-only', '-z', 'HEAD', '--').split(b'\0')
    for item in filter(None, paths):
        name = os.fsdecode(item)
        path = ROOT / name
        original = git('show', 'HEAD:' + name)
        current = path.read_bytes()
        if original == current:
            print(f'Git normalization-only status: {name}', flush=True)
            continue
        text = path.suffix in ('.lean', '.py', '.yml', '.json') or name == 'lean-toolchain'
        if text and original.replace(b'\r\n', b'\n') == current.replace(b'\r\n', b'\n'):
            print(f'CRLF/LF-only difference against HEAD: {name}', flush=True)
            continue
        raise RuntimeError(f'Tracked content differs from HEAD: {name}; HEAD SHA-256={sha(original)}, working SHA-256={sha(current)}')
    print('Tracked source content agrees with HEAD.', flush=True)


def main() -> int:
    p = argparse.ArgumentParser()
    p.add_argument('--check-checkout', action='store_true')
    p.add_argument('--self-check', action='store_true')
    p.add_argument('--plan', action='store_true')
    p.add_argument('--full', action='store_true')
    args = p.parse_args()
    if args.check_checkout:
        check_checkout()
        return 0
    if args.self_check:
        print('QAR_CACHE_V3_READY')
        return 0
    if args.plan:
        _, _, split, reason, sapkey, corekey = plan(args.full)
        output('core_enabled', str(split is not None).lower())
        output('sap_key', sapkey)
        output('core_key', corekey)
        print(reason, flush=True)
        return 0
    return execute(args.full)


if __name__ == '__main__':
    raise SystemExit(main())
