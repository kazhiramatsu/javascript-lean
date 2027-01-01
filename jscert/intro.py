import re,csv
from pathlib import Path
rows=list(csv.DictReader(open('rules.csv')))
src=Path('JRules.lean').read_text().splitlines()
out=['import JKernel','namespace JsProof.JSCert.Derives','variable {m : Model}']
for r in rows:
 i=int(r['lean_line'])-1
 k=r['constructor'];f=r['family']
 assert src[i].startswith('  | '+k+' ')
 vs=src[i].split(' '+k+' ')[1].removesuffix(' :')
 args=re.findall(r'\((v\d+) : B m',vs)
 i+=1;guards=[]
 while src[i].endswith(' →'):
  guards.append(src[i].strip()[:-2]);i+=1
 c,xs=src[i].strip().split(f+' m ')[1].split(') [',1)
 c+=')'
 children=[] if xs==']' else re.split(r', (?=\(\.(?:javascript|stat|prog|spec|expr) )',xs[:-1])
 assert len(children)+len(guards)==int(r['premises'])
 args+=['h'+str(j) for j in range(len(guards))]
 hs=['(h'+str(j)+' : '+a+')' for j,a in enumerate(guards)]
 ds=['(d'+str(j)+' : Derives m '+a+')' for j,a in enumerate(children)]
 code='theorem '+k+' '+vs+'\n    '+' '.join(hs+ds)+' :\n    Derives m '+c+' :=\n  '+['leaf','one','two'][len(children)]+' (Applies.use'+f+' ('+f+'.'+k+' '+' '.join(args)+'))'+['',' d0',' d0 d1'][len(children)]
 out.append(code)
out.append('end JsProof.JSCert.Derives')
Path('JIntro.lean').write_text('\n'.join(out)+'\n')
Path('JAudit.lean').write_text('import JIntro\n'+''.join('#print axioms JsProof.JSCert.Derives.'+r['constructor']+'\n' for r in rows))
