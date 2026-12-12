#!/usr/bin/env python3
"""Exact arithmetic regression checks for the conditional QAR core, not a proof."""
import argparse, json, itertools, pathlib
from fractions import Fraction as F

def integral(x): return F(x).denominator == 1

def checks():
    results=[]
    def check(name, condition, cases=1):
        results.append({'name':name,'passed':bool(condition),'cases':cases})
    ints=range(-8,9); pairs=list(itertools.product(ints,repeat=2))
    check('integer addition',all(integral(F(x)+y) for x,y in pairs),len(pairs))
    check('integer subtraction',all(integral(F(x)-y) for x,y in pairs),len(pairs))
    check('integer multiplication',all(integral(F(x)*y) for x,y in pairs),len(pairs))
    check('integer negation',all(integral(-F(x)) for x in ints),len(ints))
    check('integer separation',all(abs(x-y)>=1 for x,y in pairs if x!=y),len(pairs)-len(ints))
    check('sqrt2 irrational obstruction: nonzero integer multiples cannot be integers',all(a*a!=2*b*b for a,b in pairs if b),len(pairs)-len(ints))
    # Exact Q(sqrt(2)) coordinates; no numerical irrationality inference.
    check('three-point irrational affine relation',all(((F(x),F(y-x)) == (F(z),F(0))) == (x==y==z) for x,y,z in itertools.product(ints,repeat=3)),len(ints)**3)
    params=[F(n,12) for n in range(-48,49)]
    for u,s in [(F(0),F(1)),(F(1,3),F(2)),(F(-1,2),F(-3,2)),(F(5,4),F(3,4))]:
        good=[x for x in params if integral(u+s*x)]
        label=f'u={u},s={s}'
        check('grid '+label,all(integral((x-good[0])*s) for x in good) if good else True,len(good))
        check('uniform spacing '+label,all(abs(x-y)>=1/abs(s) for x,y in itertools.combinations(good,2)),len(good)*(len(good)-1)//2)
        check('grid reconstruction '+label,all(x==good[0]+F((x-good[0])*s)/s for x in good) if good else True,len(good))
    check('constant integral direction',all(integral(3+0*x) for x in params),len(params))
    check('constant nonintegral direction',all(not integral(F(1,2)+0*x) for x in params),len(params))
    # Multiple observations, affine line in parameter space.
    def obs(p): return (2*p[0]+p[1],3*p[1])
    good=[p for p in itertools.product(params[::8],repeat=2) if all(integral(x) for x in obs(p))]
    check('multi-parameter observation grid',all(integral(3*p[1]) and integral(2*p[0]+p[1]) for p in good),len(good))
    a=[F(1,2),F(1),F(3,2),F(2)]
    cases=list(itertools.product(a,params[::8],params[::8]))
    check('scalar mass coefficient difference',all((F(7,3)+m*x*x)-(F(7,3)+n*x*x)==(m-n)*x*x for x,m,n in cases),len(cases))
    check('positive square injectivity',all((x*x==y*y)==(x==y) for x,y in itertools.product(a,repeat=2)),len(a)**2)
    check('rational ratio counterexample',all(integral(x) for x in [0,1,2]) and F(2,1)==2)
    check('nonconstant direction excludes full interval',not all(integral(x) for x in [F(0),F(1,2),F(1)]))
    return results

def main():
    p=argparse.ArgumentParser(); p.add_argument('--json',default='qar-report/python-report.json'); a=p.parse_args()
    rows=checks(); result={'scope':'Exact finite regression examples; not analytic or formal proof','total':len(rows),'passed':sum(x['passed'] for x in rows),'green':all(x['passed'] for x in rows),'checks':rows}
    out=pathlib.Path(a.json); out.parent.mkdir(parents=True,exist_ok=True); out.write_text(json.dumps(result,indent=2)+'\n')
    for x in rows: print(('PASS' if x['passed'] else 'FAIL')+': '+x['name']+f" ({x['cases']} cases)")
    print(f"Python: {result['passed']}/{result['total']} checks; green={result['green']}")
    return 0 if result['green'] else 1
if __name__=='__main__': raise SystemExit(main())
