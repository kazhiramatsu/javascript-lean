from routes import *
import re
lookup={(r['symbol'],int(r['arity'])):(j,r['route']) for j,r in enumerate(rows)}
typed=list(csv.DictReader(open('typed-ops.csv')))
defs=dict(re.findall(r'^def (\S+)(.*) : E [^\n]+ :=$',Path('JFunctions.lean').read_text(),re.M))
def params(r):
 fn=r['function'];k=r['symbol'];n=int(r['arity'])
 j,t=lookup[k,n];b=defs[fn]
 # Bind all type parameters, even for zero-argument constants.
 names=[f'x{i}' for i in range(n)]
 vs=' '.join(re.findall(r'\{([ab ]+) : Ty\}',b))
 f='(@F.'+fn+(' '+vs if vs else '')+''.join(' '+x for x in names)+')'
 xs='['+', '.join(x+'.val' for x in names)+']'
 h=''.join(f' (h{i} : x{i}.val.ok = true)' for i in range(n))
 return fn,k,n,j,t,b+h,f,xs
def prefix(r,extra=''):
 fn,k,n,j,t,b,f,xs=params(r)
 s='theorem total_'+fn+b+extra+' : Safe '+f+' := by\n  apply safe\n'
 if t=='text':return s+f'  exact textRoute (s:={k}) r{j} (by decide +kernel)\n'
 if t=='pre':return s+f'  exact preRoute r{j} (by decide +kernel)\n'
 h='by simp ['+', '.join(f'h{i}' for i in range(n))+']' if n else 'rfl'
 return s+f'  '+('exact node' if t=='node' else 'apply calcOp')+f' (k:={q(k)}) (xs:={xs}) r{j} ({h})\n'
imports=''.join(f'import JRoute{i}\n' for i in range(6))+'import JValid\n'
with open('JStatic.lean','w') as f:
 f.write(imports+ns)
 for r in typed:
  if r['function']!='elaborated' and params(r)[4]!='compute':f.write(prefix(r))
 f.write(end)
