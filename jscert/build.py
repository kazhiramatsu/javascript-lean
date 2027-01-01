import os,sys,subprocess,re,hashlib
from pathlib import Path
src=Path(sys.argv[1]).resolve()/'lean'
out=Path('out').resolve()
out.mkdir(exist_ok=True)
os.environ['LEAN_PATH']=str(out)
visited=set()
def visit(name):
 p=src/(name+'.lean')
 if not p.exists() or name in visited:return
 visited.add(name)
 for dep in re.findall(r'^import (\w+)',p.read_text(),re.M):visit(dep)
 print(name,hashlib.sha256(p.read_bytes()).hexdigest(),flush=True)
 subprocess.run(['lean','-j1','-o',out/(name+'.olean'),p.name],cwd=src,check=True)
visit('ObjectRules')
for extra in ['ObjectDescriptor','ObjectDefineOwn','NumberOrder','Test262Decimal','ObjectArrayLength',
              'ObjectArrayCreate','ObjectStringExotic','Test262StringExotic','ObjectApplyArguments',
              'Test262ThrowValueLaws','Test262CompletionFlow','Test262Reflexivity',
              'Test262NumericInvalid','Test262CallbackBranch','Test262Accessor']:
 assert (src/(extra+'.lean')).is_file(),extra
 visit(extra)
# Only the actual profile adapters extend the reference dependency graph.
# Judgment inventory alone does not require compiling a profile.
for file in ('JModelRejects.lean', 'JModelAssertions.lean', 'JModelClass.lean',
             'JModelRuntime.lean', 'JModelModule.lean'):
 for name in re.findall(r'^import (Test\w+)', Path(file).read_text(), re.M):
  if not (src/(name+'.lean')).is_file():
   raise ValueError(f'missing pinned model {name}')
  visit(name)
assert (out/'ObjectRules.olean').exists()
