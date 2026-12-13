#!/usr/bin/env python3
"""Generate a complete QAR audit and reject missing/duplicate/forbidden reports."""
import argparse, collections, hashlib, json, pathlib, re, subprocess, sys
ROOT = pathlib.Path(__file__).resolve().parent
REPORT = ROOT / 'qar-report'
MANIFEST = ROOT / 'verification-manifest.json'

def digest(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

def write(name, obj):
    REPORT.mkdir(exist_ok=True)
    (REPORT / name).write_text(json.dumps(obj, indent=2, ensure_ascii=False) + '\n', encoding='utf-8')

def uncomment(s):
    # Nested Lean block comments and line comments; preserve newlines.
    out = []; i = depth = 0; quoted = False
    while i < len(s):
        if depth:
            if s.startswith('/-', i): depth += 1; i += 2
            elif s.startswith('-/', i): depth -= 1; i += 2
            else:
                if s[i] == '\n': out.append('\n')
                i += 1
        elif not quoted and s.startswith('/-', i): depth = 1; out.append(' '); i += 2
        elif not quoted and s.startswith('--', i):
            j = s.find('\n', i); i = len(s) if j == -1 else j
        else:
            c = s[i]; out.append(c); i += 1
            if quoted and c == '\\' and i < len(s): out.append(s[i]); i += 1
            elif c == '"': quoted = not quoted
    if depth: raise ValueError('Unterminated block comment')
    return ''.join(out)

def prepare():
    m = json.loads(MANIFEST.read_text())
    assert digest(ROOT / 'SAP.lean') == m['sap_sha256'], 'SAP source changed'
    assert (ROOT / 'lean-toolchain').read_text().strip() == m['toolchain']
    lock = json.loads((ROOT/'lake-manifest.json').read_text())
    assert next(x['rev'] for x in lock['packages'] if x['name']=='mathlib') == m['mathlib_commit']
    targets = []; hashes = {'SAP.lean': digest(ROOT / 'SAP.lean')}
    for name in m['sources']:
        path = ROOT / name; hashes[name] = digest(path)
        code = uncomment(path.read_text(encoding='utf-8'))
        if re.search(r'\b(?:sorry|admit|sorryAx)\b|(?m:^[ \t]*(?:private\s+|public\s+)?axiom\b)', code):
            raise ValueError(f'Forbidden proof placeholder or axiom in {name}')
        # Project convention: public theorem/lemma declarations at column 1, namespace QAR.
        names = re.findall(r'^(?:(?:public|protected|noncomputable)\s+)*(?:theorem|lemma)\s+([^\s:{(]+)', code, re.M)
        targets.extend('QAR.'+n for n in names)
    assert len(targets) == len(set(targets)), 'Duplicate declaration names'
    missing = set(m['required_reports']) - set(targets)
    assert not missing, f'Missing baseline targets: {sorted(missing)}'
    REPORT.mkdir(exist_ok=True)
    (REPORT/'targets.txt').write_text('\n'.join(targets)+'\n')
    (ROOT/'QARAudit.lean').write_text('module\n\nimport QARTransfer\n\n' + ''.join(f'#print axioms {t}\n' for t in targets), encoding='utf-8')
    write('source-manifest.json',{'sources':hashes,'expected_reports':targets,'toolchain':m['toolchain'],'mathlib_commit':m['mathlib_commit'],'scope':m['scope']})
    print(f'Prepared {len(targets)} QAR targets; SAP SHA-256 confirmed.', flush=True)
    return m, targets

def audit(path, targets, permitted):
    counts=collections.Counter(); forbidden={}; unexpected=[]
    content=path.read_text(encoding='utf-8', errors='replace')
    # Lean may wrap a long axiom report across several physical lines.
    # Parse complete reports, retaining every axiom and all audit checks.
    for match in re.finditer(r"'([^'\n]+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", content):
        name, raw=match.groups(); counts[name]+=1
        bad=set(a.strip() for a in (raw or '').split(',') if a.strip())-set(permitted)
        if bad: forbidden[name]=sorted(bad)
        if name not in targets: unexpected.append(name)
    missing=sorted(set(targets)-set(counts)); duplicate=sorted(k for k,v in counts.items() if v!=1)
    diagnostics=[l for l in content.splitlines() if re.search(r'\b(?:error|warning):',l,re.I)]
    return {'expected':len(targets),'accepted':sum(counts[t]==1 and t not in forbidden for t in targets),'missing':missing,'duplicate':duplicate,'unexpected':unexpected,'forbidden_axioms':forbidden,'diagnostics':diagnostics,'green':not any([missing,duplicate,unexpected,forbidden,diagnostics])}

def run_log(cmd, filename):
    with (REPORT/filename).open('w',encoding='utf-8') as log:
        proc=subprocess.Popen(cmd,cwd=ROOT,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True,encoding='utf-8',errors='replace')
        for line in proc.stdout:
            log.write(line); print(line,end='',flush=True)
        return proc.wait()

def main():
    parser=argparse.ArgumentParser(); parser.add_argument('--prepare-only',action='store_true'); args=parser.parse_args()
    try:
        m,targets=prepare()
        if args.prepare_only: return 0
        build=run_log(['lake','build','QARTransfer'],'build.log')
        if build: raise RuntimeError(f'Lake build failed: {build}')
        rc=run_log(['lake','env','lean','QARAudit.lean'],'axioms.log')
        result=audit(REPORT/'axioms.log',targets,m['permitted_axioms']); result['exit_code']=rc; result['green'] &= rc==0
        write('lean-report.json',result)
        print(f"QAR: {result['accepted']}/{result['expected']} reports; green={result['green']}")
        return 0 if result['green'] else 1
    except Exception as exc:
        write('lean-report.json',{'green':False,'error':str(exc)})
        print(str(exc),file=sys.stderr); return 1
if __name__=='__main__': raise SystemExit(main())
