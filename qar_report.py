#!/usr/bin/env python3
"""Final QAR gate: validate original audit and print focused diagnostics."""
import json, os, pathlib, re, subprocess

R = pathlib.Path('qar-report')
def read(name):
    p = R / name
    return p.read_text(encoding='utf-8', errors='replace') if p.is_file() else ''
def require(ok, message):
    if not ok:
        raise ValueError(message)
def load(name):
    return json.loads(read(name))
def diagnostics(name):
    boundary = re.compile(r"^(?:error|warning|info):|^\s*(?:trace:|[ℹ✖✔]\s*\[|Some required targets|Build completed|Lake build failed)|^'[^'\n]+' (?:depends on axioms|does not depend on any axioms)|^QAR:")
    block = []
    for line in read(name).splitlines():
        if boundary.match(line):
            if block: yield '\n'.join(block).rstrip()
            block = [line] if line.startswith(('error:', 'warning:')) else []
        elif block:
            block.append(line)
    if block: yield '\n'.join(block).rstrip()

def main():
    R.mkdir(exist_ok=True)
    lines, failures = ['QAR full dynamic axiom and diagnostics report'], []
    for key in ('PREPARE', 'PYTHON_CHECKS', 'LEAN_SETUP', 'LEAN_CHECKS'):
        status = os.environ.get(key, 'missing')
        lines.append(f'{key}: {status}')
        if status != 'success': failures.append(f'{key}: {status}')
    targets = read('targets.txt').splitlines()
    lines += [read('commit.txt').strip(), read('lean-version.txt').strip(), f'Registered: {len(targets)}']
    try:
        a = load('lean-report.json')
        lines.append(json.dumps(a, indent=2, ensure_ascii=False))
        require(a.get('green') is True and a.get('exit_code') == 0, 'Lean audit not green')
        require(subprocess.run(['sha256sum', '-c', '--quiet', str(R/'original.sha256')], capture_output=True).returncode == 0, 'Source integrity check failed')
        require((R/'original-source-manifest.json').read_bytes() == (R/'source-manifest.json').read_bytes(), 'Source manifest changed')
        m = load('original-source-manifest.json')
        require(targets and targets == m['expected_reports'] and len(targets) == len(set(targets)), 'Target inventory mismatch')
        import verify
        p = json.loads(pathlib.Path('verification-manifest.json').read_text())
        b = verify.audit(R/'axioms.log', targets, p['permitted_axioms'])
        require(b['green'] and b['expected'] == b['accepted'] == len(targets), 'Incomplete axiom audit')
        require(all(a.get(k) == v for k, v in b.items()), 'Audit report/log mismatch')
        lines.append(f'Full axiom audit accepted: {len(targets)}/{len(targets)}; source integrity passed.')
    except Exception as exc:
        failures.append(f'Lean certificate: {exc}')
    try:
        p = load('python-report.json')
        lines.append(f"Python: {p['passed']}/{p['total']} checks; green={p['green']}")
        require(p['green'] is True and p['passed'] == p['total'] == len(p['checks']) > 0 and all(c['passed'] is True for c in p['checks']), 'Python checks incomplete')
    except Exception as exc:
        failures.append(f'Python certificate: {exc}')
    blocks = list(dict.fromkeys(b for name in ('build.log', 'axioms.log', 'verification.log') for b in diagnostics(name)))
    lines += ['Lean diagnostic blocks (complete goals):'] + (blocks or ['None reported'])
    if os.environ.get('PREPARE') != 'success': lines += ['Preparation log:', read('prepare.log')]
    if os.environ.get('PYTHON_CHECKS') != 'success': lines += ['Python log:', read('python.log')]
    if os.environ.get('LEAN_CHECKS') != 'success' and not blocks: lines += ['Verification log tail:', '\n'.join(read('verification.log').splitlines()[-80:])]
    lines += ['Result: ' + ('FAILED' if failures else 'GREEN')] + ['FAIL: '+x for x in failures]
    report = '\n\n'.join(lines)+'\n'
    (R/'diagnostics.txt').write_text(report, encoding='utf-8')
    limit = 120000
    print(report if len(report) <= limit else report[:limit//2]+'\n[Full diagnostics.txt in artifact]\n'+report[-limit//2:], end='')
    return 1 if failures else 0

if __name__ == '__main__':
    raise SystemExit(main())
