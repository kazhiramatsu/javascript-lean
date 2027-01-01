from extract import *
import json,hashlib
assert hashlib.sha256((base/'JsPrettyRules.v').read_bytes()).hexdigest()==Path('source.sha256').read_text().strip()
assert len(rows)==938
from infer import *
sig=signatures(clean)
implicit={}
for l in lines[:63]:
 m=re.fullmatch(r'Implicit Type (.*?) : (.*)\.',l.strip())
 if m:
  for x in m[1].split():implicit[x]=m[2]
sym=collections.Counter()
def q(x):return json.dumps(x,ensure_ascii=False)
def op(name,args):
 sym[name,len(args)]+=1
 return '(m.op '+q(name)+' ['+', '.join(args)+'])'
def tokens(s):
 a=re.findall(r'''"[^"]*"|[\w']+(?:\.[\w']+)*|:=|::|\+\+|<>|<=|>=|/\\|\\/|&&|\|\||%\w+|\S''',s)
 assert ''.join(a).replace(' ','')==s.replace(' ','')
 stack=[[]]
 for x in a:
  if x=='(':stack.append([])
  elif x==')':
   group=stack.pop();stack[-1].append(group)
  elif x.startswith("%"):stack[-1][-1]=[stack[-1][-1],x]
  else:stack[-1].append(x)
 assert len(stack)==1
 return stack[0]
def unwrap(z):
 while len(z)==1 and isinstance(z[0],list):z=z[0]
 return z
def nest(xs,vs):
 if not xs:return ''
 return ' '.join('('+x+' : B m '+q(vs[x])+')' for x in xs)
def condition(z,env):
 z=unwrap(z)
 if z[0]=="If":
  i=z.index("then");j=z.index("else");return "(choose "+condition(z[1:i],env)+" "+condition(z[i+1:j],env)+" "+condition(z[j+1:],env)+")"
 if z[0] in ('exists','forall'):
  i=z.index(',');vs=z[1:i];e=env.copy();bb=[]
  for v in vs:
   typ=implicit.get(v,{"oes'":'list (option expr)','bd':'funcbody'}.get(v));assert typ,v
   ident='local'+str(len(bb));bb.append('('+ident+' : B m '+q(typ)+')');e[v]=ident+'.val'
  return '('+('∃ ' if z[0]=='exists' else '∀ ')+' '.join(bb)+', '+condition(z[i+1:],e)+')'
 for a,b in [('\\/','∨'),('/\\','∧')]:
  if a in z:
   i=z.index(a);return '('+condition(z[:i],env)+' '+b+' '+condition(z[i+1:],env)+')'
 if z[0]=='~':return '(¬ '+condition(z[1:],env)+')'
 if z==['True'] or z==['False']:return z[0]
 for a,b in [('=','='),('<>','≠')]:
  if a in z:
   i=z.index(a);return '('+term(z[:i],env)+' '+b+' '+term(z[i+1:],env)+')'
 if z[-1]=='%Z':return condition(z[:-1],env)
 return '(m.holds '+term(z,env)+')'
def term(z,env):
 z=unwrap(z)
 if ":" in z:return op("asType",[term(z[:z.index(":")],env),term(z[z.index(":")+1:],env)])
 if z[-1] in ('%Z','%string'):return op(z[-1],[term(z[:-1],env)])
 if z[0] in ('if','If'):
  i=z.index('then');j=z.index('else')
  return '(choose '+condition(z[1:i],env)+' '+term(z[i+1:j],env)+' '+term(z[j+1:],env)+')'
 if z[0]=='=':return op('eqSection',[term(z[1:],env)])
 if z[0]=='@':return op('@'+z[1],[term([v],env) for v in z[2:]])
 for name in [',','||','&&','<','>','<=','>=','::','++','&','+','-']:
  if name in z:
   i=z.index(name)
   if not i and name=='-':return op('neg',[term(z[1:],env)])
   return op(name,[term(z[:i],env),term(z[i+1:],env)])
 h=z[0];args=[term([v],env) for v in z[1:]]
 if isinstance(h,list):return op('apply',[term(h,env)]+args)
 if h in env:return env[h] if not args else op('apply',[env[h]]+args)
 assert re.fullmatch(r'''[\w'.]+|"[^"]*"''',h),h
 return op(h,args)
def desugar(b):
 b=b.replace("(v,args') = (match args with nil => (undef,nil) | v::args' => (v,args') end)","((args = nil /\\ v = undef /\\ args' = nil) \\/ args = v :: args')")
 b=b.replace('(match bdo with | None => True | Some bd => funcbody_empty bd end)','(bdo = None \\/ (exists bd, bdo = Some bd /\\ funcbody_empty bd))')
 if "A' = match A with" in b:
  m=re.search(r"A' = match A with \| attributes_data_of Ad => (.*?) \| attributes_accessor_of Aa => (.*?) end",b)
  b=b.replace(m[0],f"((exists Ad, A = attributes_data_of Ad /\\ A' = {m[1]}) \\/ (exists Aa, A = attributes_accessor_of Aa /\\ A' = {m[2]}))")
 assert 'match ' not in b
 return b
def translate(k,b):
 head,body=b[7:].split(',',1)
 vs={};env={};sorts={}
 for spec in tokens(head):
  if isinstance(spec,list):
   i=spec.index(':');names=spec[:i];ty=' '.join(re.findall(r"[\w']+|[()*]",str(spec[i+1:]).replace("'","")))
  else:names=[spec];ty=implicit.get(re.sub(r"[0-9']+$",'',spec),'?'+k+'.'+spec)
  for name in names:
   if name in vs:
    assert k=='red_spec_object_define_own_prop_array_3_3a' and name=='o';continue
   ident='v'+str(len(vs));env[name]=ident+'.val';vs[name]=ident;sorts[ident]=ty
 acc=collections.defaultdict(set)
 for piece in body.split('->'):infer(tokens(piece),sig,vs,acc)
 for name,ident in vs.items():
  if sorts[ident].startswith('?'):sorts[ident]=pick(name,acc[name],k)
  sorts[ident]=re.sub(r'\s*\*\s*',' * ',sorts[ident]).replace('(specret int)','specret int').replace('(specret value)','specret value').replace('specret list value','specret (list value)').replace('specret value * value','specret (value * value)')
 body=desugar(body)
 while body.strip().startswith('let '):
  m=re.match(r"\s*let (\w+) := (.*?) in (.*)",body);env[m[1]]=term(tokens(m[2]),env);body=m[3]
 args=[];kinds=[]
 for part in body.split('->'):
  z=tokens(part)
  if isinstance(z[0],str) and z[0].startswith('red_'):
   tag=z[0][4:];assert len(z)==(3 if tag=='javascript' else 5),(k,part,z)
   args.append('(.'+tag+' '+' '.join(term([x],env) for x in z[1:])+')')
   kinds.append(tag)
  else:
   assert 'red_' not in part
   args.append(condition(z,env));kinds.append('guard')
 assert kinds[-1]!='guard'
 guards=[v for v,t in zip(args,kinds) if t=='guard']
 children=[v for v,t in zip(args[:-1],kinds) if t!='guard']
 impl='  | '+k+' '+nest(sorts,sorts)+' :\n      '+' →\n      '.join(guards+[batch+' m '+args[-1]+' ['+', '.join(children)+']'])
 return impl,kinds,{x:sorts[t] for x,t in vs.items()}
out=['import JBase','namespace JsProof.JSCert','set_option maxHeartbeats 0','set_option maxRecDepth 5000']
records=[];batches=[]
for ix,(j,i,rule) in enumerate(rows):
 if ix%24==0:
  batch='Family%02d'%(ix//24);batches.append(batch)
  out.append('inductive '+batch+' (m : Model) : Goal m.D → List (Goal m.D) → Prop where')
 try:code,kinds,ctx=translate(rule,rules[rule])
 except Exception:print(rule,rules[rule][:380]);raise
 assert kinds[-1]==j[4:]
 records.append([i,rule,j,sum(t.count('\n')+1 for t in out)+1,len(kinds)-1,kinds.count('guard'),json.dumps(ctx),rules[rule],batch,'.'.join([batch,rule]),';'.join(kinds[:-1])])
 out.append(code)
out.append('inductive Applies (m : Model) : Goal m.D → List (Goal m.D) → Prop where')
for b in batches:out.append('  | use'+b+' : '+b+' m g xs → Applies m g xs')
out.append('end JsProof.JSCert')
Path('JRules.lean').write_text('\n'.join(out)+'\n')
with open('rules.csv','w') as f:
 w=csv.writer(f);w.writerow(['coq_line','constructor','judgement','lean_line','premises','guards','binders','coq','family','lean','premise_order']);w.writerows(records)
with open('symbols.csv','w') as f:
 w=csv.writer(f);w.writerow(['symbol','arity','uses']);w.writerows([*k,v] for k,v in sorted(sym.items()))
print(len(records),sum(r[4] for r in records),sum(r[5] for r in records),len(sym))
