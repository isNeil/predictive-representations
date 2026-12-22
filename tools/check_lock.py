from pathlib import Path
import json,hashlib,subprocess,sys,re,os
root=Path(__file__).resolve().parents[1]
data=json.loads((root/"lean-dependencies.json").read_text(encoding="utf-8-sig"))
def require(cond,msg):
    if not cond:
        raise SystemExit(msg)
def digest(f):
    return hashlib.sha256(f.read_bytes()).hexdigest()
toolchain=(root/"lean-toolchain").read_text(encoding="utf8").strip()
require(toolchain==data["toolchain"],"Unexpected Lean toolchain")
sources={f.relative_to(root).as_posix():digest(f) for f in (root/"proofs").rglob("*.lean")}
require(sources==data["proofs"],"Lean source list or contents changed")
require(data['mathlib']['revision'] in (root/'lakefile.toml').read_text(encoding='utf8'),"Lake revision differs")
print(len(sources),"Lean sources match",toolchain)
if len(sys.argv)>1:
    lib=Path(sys.argv[1]).resolve()
    version=subprocess.check_output([os.environ.get("LEAN_EXE","lean"),"--version"],text=True)
    require(re.search(r'version 4\.24\.0\b',version),"Lean version differs")
    require((lib/'lean-toolchain').read_text(encoding='utf8').strip()==toolchain,"Mathlib toolchain differs")
    packages=json.loads((lib/'lake-manifest.json').read_text(encoding='utf8'))['packages']
    require({p['name']:[p['url'],p['rev']] for p in packages}==data['packages'],"Mathlib manifest revisions differ")
    if (lib/".git").exists():
        head=subprocess.check_output(["git","-C",str(lib),"rev-parse","HEAD"],text=True).strip()
        require(head==data["mathlib"]["revision"],"Mathlib git revision differs")
        print("Mathlib git HEAD matches the pin")
    else:
        print("Mathlib is an extracted tree. No git HEAD available.")
    print(len(packages),"dependency revisions match the Mathlib manifest")
