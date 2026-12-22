"""Compile the shared-code proof in a fresh directory with Lean 4.24.0."""
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor,as_completed
import argparse,os,hashlib,tempfile,subprocess,re,json,sys
root=Path(__file__).resolve().parents[1]
src=root/'proofs/PaperI/Shared'
parser=argparse.ArgumentParser()
parser.add_argument('output',type=Path,nargs='?')
parser.add_argument('--jobs',type=int,default=2)
args=parser.parse_args()
out=Path(tempfile.mkdtemp(prefix='shared-',dir=args.output)).resolve()
print(out,flush=True)
env=dict(os.environ,LEAN_PATH=os.pathsep.join(filter(None,[str(out),os.environ.get("LEAN_PATH","")])))
lean=env.get('LEAN_EXE','lean')
ver=subprocess.check_output([lean,'--version'],text=True).strip()
if 'version 4.24.0' not in ver:raise SystemExit(ver)
(out/'setup.txt').write_text(ver+'\n'+env['LEAN_PATH'],encoding='utf8')
mods={p.stem:p for p in src.glob('*.lean')}
def sha(f):return hashlib.sha256(f.read_bytes()).hexdigest()
def text(f):return f.read_text(encoding='utf-8-sig')
def deps(f):
    imports=set(re.findall(r'(?m)^import +(\S+)',text(f)))
    other={x for x in imports if not x.startswith('Mathlib.')}-set(mods)
    if other:raise ValueError((f,other))
    return imports & set(mods)
graph={m:deps(p) for m,p in mods.items()}
if len(mods)!=34:raise ValueError(len(mods))
def compile_mod(m):
    f=mods[m]
    if re.search(r'\b(sorry|admit|axiom|unsafe|native_decide|partial)\b',text(f)):raise ValueError(m)
    path=out/(m+'.olean')
    cmd=[lean,'-j2','-DwarningAsError=true','-R',str(src),'-o',str(path),str(f)]
    z=subprocess.run(cmd,cwd=root,env=env,capture_output=True)
    log=(z.stdout+z.stderr).decode('utf8')
    (out/(m+'.log')).write_text(subprocess.list2cmdline(cmd)+'\n'+log+'\nexit='+str(z.returncode),encoding='utf8')
    if z.returncode:raise ValueError((m,log[:1300]))
    audit={a:sorted(x.strip() for x in b.split(',')) for a,b in re.findall(r"'([^'\n]+)' depends on axioms:\s*\[([^]]*)\]",log)}
    audit.update({s:[] for s in re.findall(r"'([^'\n]+)' does not depend on any axioms",log)})
    queries=re.findall(r'(?m)^#print axioms (\S+)',text(f))
    if not queries or not all(any(n==x or n.endswith('.'+x) for n in audit) for x in queries):raise ValueError((m,queries,audit))
    if any(set(xs)-{'propext','Quot.sound','Classical.choice'} for xs in audit.values()):raise ValueError(audit)
    return dict(source=sha(f),olean=sha(path),imports=sorted(graph[m]),axioms=audit)
done={}
todo=set(mods)
with ThreadPoolExecutor(max_workers=args.jobs) as pool:
    pending={}
    while todo or pending:
        for m in sorted(todo):
            if graph[m]<=done.keys():
                pending[pool.submit(compile_mod,m)]=m
                todo.remove(m)
        if not pending:raise ValueError('cycle in proof imports')
        fut=next(as_completed(pending))
        m=pending.pop(fut)
        done[m]=fut.result()
        print(m,len(done[m]['axioms']),flush=True)
        (out/'manifest.json').write_text(json.dumps(done,sort_keys=True,indent=2),encoding='utf8')
print(len(done),'files,',len({n for v in done.values() for n in v['axioms']}),'named axiom reports')
