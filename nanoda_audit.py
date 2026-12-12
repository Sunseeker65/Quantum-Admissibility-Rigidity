#!/usr/bin/env python3
"""Fail closed on checker errors AND pretty-printer diagnostics."""
import argparse,json,pathlib,re
p=argparse.ArgumentParser(); p.add_argument('--exit-code',type=int,required=True); p.add_argument('--log',required=True); p.add_argument('--json',required=True); a=p.parse_args()
s=pathlib.Path(a.log).read_text(errors='replace')
m=re.search(r'Checked\s+(\d+)\s+declarations\s+with\s+no\s+typechecker\s+errors\b',s,re.I)
printer=re.search(r'(\d+)\s+pretty\s+printer\s+errors?',s,re.I)
printer_bad=bool(re.search(r'Unable to print axioms|pretty[ -]print(?:er|ing)?\s+(?:error|failed)',s,re.I))
if printer and int(printer[1])==0:
    printer_bad=bool(re.search(r'Unable to print axioms',s,re.I))
green=a.exit_code==0 and bool(m) and int(m[1])>0 and not printer_bad and (not printer or int(printer[1])==0)
r={'green':green,'exit_code':a.exit_code,'checked_declarations':int(m[1]) if m else None,'typechecker_success_summary':bool(m),'pretty_printer_errors':int(printer[1]) if printer else None,'pretty_printer_diagnostic':printer_bad,'scope':'QAR target proofs and exported dependencies; no semantic or analytic instantiation certification'}
pathlib.Path(a.json).write_text(json.dumps(r,indent=2)+'\n'); print(json.dumps(r,indent=2)); raise SystemExit(0 if green else 1)
