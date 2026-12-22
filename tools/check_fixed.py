"""Check the fixed-target section in a fresh directory using Lean and Mathlib on LEAN_PATH."""
from pathlib import Path
import sys, os, hashlib, subprocess, re, csv, tempfile
root=Path(__file__).resolve().parents[1]
source=root/'proofs/PaperI/FixedTarget'
from argparse import ArgumentParser
parser=ArgumentParser()
parser.add_argument('output',type=Path,nargs='?')
parser.add_argument('--four-cells', action='store_true')
args=parser.parse_args()
modules=['AnglesI','FourCells'] if args.four_cells else ['RiskA','DenseA','DecodeA','LimitA','SquareA','FixedTarget']
lean=os.environ.get('LEAN_EXE','lean')
ver=subprocess.check_output([lean,'--version'],cwd=root).decode().strip()
if 'version 4.24.0' not in ver:raise SystemExit('Use Lean 4.24.0')
out=Path(tempfile.mkdtemp(prefix='columns-' if args.four_cells else 'fixed-',dir=args.output)).resolve()
print(out,flush=True)
env=dict(os.environ,LEAN_PATH=os.pathsep.join([str(out),os.environ.get('LEAN_PATH','')]))
(out/'setup.txt').write_text(ver+'\n'+env['LEAN_PATH'],encoding='utf8')
def sha(p): return hashlib.sha256(p.read_bytes()).hexdigest()
checked={}
with (out/'manifest.tsv').open('w',encoding='utf-8',newline='') as h:
 t=csv.writer(h,delimiter='\t')
 t.writerow(['module','source_sha256','exit','olean_sha256','log_sha256'])
 for m in modules:
  f=source/(m+'.lean')
  src=f.read_text(encoding='utf-8-sig')
  if re.search(r'\b(sorry|admit|axiom|unsafe|native_decide)\b',src):raise ValueError(m)
  cmd=[lean,'-j2','-DwarningAsError=true','-R',str(source),'-o',str(out/(m+'.olean')),str(f)]
  res=subprocess.run(cmd,cwd=root,env=env,capture_output=True)
  log=(res.stdout+res.stderr).decode('utf8')
  path=out/(m+'.log')
  path.write_text(subprocess.list2cmdline(cmd)+'\n'+log+'\nexit='+str(res.returncode),encoding='utf8')
  t.writerow([m,sha(f),res.returncode,sha(out/(m+'.olean')) if not res.returncode else '',sha(path)])
  h.flush()
  if res.returncode: print(log[:4000]);sys.exit(res.returncode)
  audit={a:set(u.strip() for u in b.split(',')) for a,b in re.findall(r"'([^'\n]+)' depends on axioms:\s*\[([^]]*)\]",log)}
  audit.update({k:set() for k in re.findall(r"'([^'\n]+)' does not depend on any axioms",log)})
  names=set(re.findall(r'^#print axioms (\S+)',src,re.M))
  if not names or not all(any(k==x or k.endswith('.'+x) for k in audit) for x in names):raise ValueError((m,names,audit))
  if not set.union(*audit.values())<={'propext','Classical.choice','Quot.sound'}:raise ValueError(audit)
  print(m,len(audit),flush=True)
  checked.update(audit)
(out/'axioms.tsv').write_text('name\taxioms\n'+''.join(k+'\t'+' '.join(sorted(v))+'\n' for k,v in sorted(checked.items())),encoding='utf8')
print('verified',len(checked))
