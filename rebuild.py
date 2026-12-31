"""Run with Python >=3.10. Pass lean executable and a populated Mathlib 4.8 directory."""
from pathlib import Path
import os, sys, re, hashlib, subprocess, tempfile
root=Path(__file__).resolve().parent
src=root/'Lean'
lean=Path(sys.argv[1]).resolve()
math=Path(sys.argv[2]).resolve()
os.chdir(src)
def require(cond,msg):
    if not cond: raise RuntimeError(msg)
version=subprocess.check_output([lean,'--version'],text=True)
print(version.strip())
require('version 4.8.0,' in version,'Lean version')
for name in ['lean-toolchain','lake-manifest.json','lakefile.lean']:
    require((math/name).read_bytes()==(root/'pins'/name).read_bytes(),name)
sources={p.stem:p.read_text(encoding='utf8') for p in sorted(src.glob('*.lean'))}
require(len(sources)==41,'source count')
for key,s in sources.items():
    require(not re.search(r'\b(sorry|sorryAx|admit|axiom|unsafe|native_decide)\b',s),key)
    print(key,hashlib.sha256((src/(key+'.lean')).read_bytes()).hexdigest())
print('source scan OK')
with tempfile.TemporaryDirectory(prefix="square4-") as tmp:
    libs=[Path(tmp),math/'.lake/build/lib',*sorted(math.glob('.lake/packages/*/.lake/build/lib'))]
    env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,libs)))
    done=set()
    def build(k):
        if k in done: return
        for m in re.findall(r'^import (\w+)',sources[k],re.M):
            if m in sources: build(m)
        print('BUILD',k,flush=True)
        r=subprocess.run([lean,'-o',str(Path(tmp)/(k+'.olean')),k+'.lean'],env=env,
                          stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        out=r.stdout.decode('utf8',errors='replace')
        print(out,flush=True)
        require(r.returncode==0 and 'sorryAx' not in out,k)
        done.add(k)
    for k in sources: build(k)
    names=['Cutoff.'+s for s in ('all_sizes','exact_qubit_cutoff','exact_algebraic_cutoff','exact_open_cutoff')]+['Certificate.mod2_full_rank','Certificate.complex_null']
    query='import Audit\n'+''.join('#check Square4.'+n+'\n#print axioms Square4.'+n+'\n' for n in names)
    out=subprocess.check_output([lean,'--stdin'],input=query.encode(),env=env).decode()
    print(out)
    for n in names:
        match=re.search("'Square4."+re.escape(n)+r"' depends on axioms: \[([^\]]+)\]",out)
        require(match and set(match[1].split(', '))=={'Classical.choice','propext','Quot.sound'},n)
    print('PASS',len(done),'modules and',len(names),'axiom lists')
