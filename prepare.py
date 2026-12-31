"""Prepare a new dependencies directory. Requires Python 3.10+, tar, curl and Lean 4.8.0."""
from pathlib import Path
import json, sys, os, subprocess
root=Path(__file__).resolve().parent
lean=Path(sys.argv[1]).resolve()
work=Path(sys.argv[2]).resolve()
work.mkdir(exist_ok=False)
def fetch(repo,rev,path):
    path.mkdir(parents=True)
    archive=work/(path.name+'.tar.gz')
    subprocess.run(['curl','-fLsS','--retry','3',f'https://codeload.github.com/{repo}/tar.gz/{rev}','-o',str(archive)],check=True)
    subprocess.run(['tar','-xf',str(archive),'-C',str(path),'--strip-components','1'],check=True)
m=work/'mathlib'
fetch('leanprover-community/mathlib4','b5eba595428809e96f3ed113bc7ba776c5f801ac',m)
for name in ('lakefile.lean','lake-manifest.json','lean-toolchain'):
    if (m/name).read_bytes()!=(root/'pins'/name).read_bytes():raise ValueError(name)
for p in json.loads((root/'pins/lake-manifest.json').read_text())['packages']:
    fetch(p['url'].removeprefix('https://github.com/').removesuffix('.git'),p['rev'],m/'.lake/packages'/p['name'])
env=dict(os.environ,LEAN_PATH='.',PATH=str(lean.parent)+os.pathsep+os.environ['PATH'])
for name in ['IO','Hashing','Requests']:
    subprocess.run([lean,'-o',f'Cache/{name}.olean',f'Cache/{name}.lean'],cwd=m,env=env,check=True)
mods='Mathlib/Analysis/Complex/Polynomial.lean Mathlib/Algebra/QuadraticDiscriminant.lean Mathlib/Tactic/LinearCombination.lean Mathlib/Data/Complex/Basic.lean Mathlib/Data/List/Perm.lean Mathlib/Algebra/BigOperators/Ring.lean Mathlib/Algebra/BigOperators/GroupWithZero/Finset.lean Mathlib/Data/Fintype/Pi.lean Mathlib/Data/Fintype/BigOperators.lean Mathlib/Data/List/GetD.lean Mathlib/Data/List/OfFn.lean Mathlib/Tactic/IntervalCases.lean Mathlib/LinearAlgebra/FiniteDimensional.lean Mathlib/LinearAlgebra/Dimension/Constructions.lean Mathlib/RingTheory/Algebraic.lean Mathlib/LinearAlgebra/Matrix/NonsingularInverse.lean Mathlib/Data/ZMod/Basic.lean Mathlib/LinearAlgebra/Matrix/Block.lean'.split()
subprocess.run([lean,'--run','Cache/Main.lean','get',*mods],cwd=m,env=env,check=True)
