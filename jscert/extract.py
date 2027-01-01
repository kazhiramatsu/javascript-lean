from pathlib import Path
import sys,re,collections,csv
base=Path(sys.argv[1])/'coq'
def clean(file):
    s=(base/file).read_text()
    while '(*' in s:
        s,n=re.subn(r'\(\*(?:(?!\(\*|\*\)).)*\*\)',lambda m:' '+('\n'*m[0].count('\n')),s,flags=re.S)
        assert n
    return s.splitlines()
rows=[]
for i,line in enumerate(clean('JsPrettyRules.v'),1):
    decl=re.match(r'^(?:Inductive|with) (red_\w+)',line)
    if decl: judgment=decl[1]
    m=re.match(r"^\s*\|\s*(red_[\w']+)\s*:",line)
    if m:rows.append((judgment,i,m[1]))
assert len(set(n for _,_,n in rows))==len(rows)
lines=clean('JsPrettyRules.v')
rules={}
for (j,i,k),stop in zip(rows,[77,]*0+[y[1] for y in rows[1:]]+[len(lines)+1]):
 b=' '.join(' '.join(lines[i-1:stop-1]).split()).split('with red_')[0].strip().removesuffix('.').strip()
 b=b.split(':',1)[1].strip()
 rules[k]=b
