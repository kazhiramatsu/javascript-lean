import csv,json
from pathlib import Path
rows=list(csv.DictReader(open('operations.csv')))
q=lambda s:json.dumps(s,ensure_ascii=False)
ns='namespace JsProof.JSCert.Typed.Total\nopen Concrete\nset_option maxRecDepth 16000\nset_option maxHeartbeats 8000000\n'
end='end JsProof.JSCert.Typed.Total\n'
if __name__=='__main__':
 for i in range(6):
  with open(f'JRoute{i}.lean','w') as f:
   print('import JTotal\n'+ns,file=f)
   for j,r in enumerate(rows):
    if j%6!=i:continue
    k,n,t=q(r['symbol']),r['arity'],q(r['route'])
    print(f'theorem r{j} : route {k} {n} = some ({k},{n},{t}) := by decide +kernel',file=f)
   print(end,file=f)
