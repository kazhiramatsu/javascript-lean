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
for extra in ['ObjectDescriptor','NumberOrder','Test262Decimal','ObjectArrayLength',
              'ObjectArrayCreate','ObjectApplyArguments','Test262ThrowValueLaws']:
 assert (src/(extra+'.lean')).is_file(),extra
 visit(extra)
assert (out/'ObjectRules.olean').exists()
