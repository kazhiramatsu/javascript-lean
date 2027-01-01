from pathlib import Path
import csv,re
rows=list(csv.DictReader(open('rules.csv')))
audit=set(re.findall(r"^'JsProof.JSCert.Derives.(.+)' (?:depends|does not)",Path('intro.audit').read_text(),re.M))
intro={s.split()[1]:i for i,s in enumerate(Path('JIntro.lean').read_text().splitlines(),1) if s.startswith('theorem ')}
used={f:set(re.findall(r'Derives\.(red_[\w\x27]+)',Path(f).read_text())) for f in ['JOrdinary.lean','JFinally.lean']}
assert audit==set(intro)=={r['constructor'] for r in rows}
with open('review.csv','w',encoding='utf-8-sig',newline='') as out:
 writer=csv.writer(out)
 writer.writerow(['rule','judgment','coq_url','family_line','intro_line','premise_order','compiled','direct_use','coq_equivalence'])
 for r in rows:
  k=r['constructor']
  writer.writerow([k,r['judgement'],'https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsPrettyRules.v#L'+r['coq_line'],r['lean_line'],intro[k],r['premise_order'],'yes',','.join(f for f in used if k in used[f]),'unchecked'])
