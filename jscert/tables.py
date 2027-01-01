from extract import clean
from infer import signatures
import re,json,csv
from pathlib import Path
quote=lambda s:json.dumps(s,ensure_ascii=False)
sig=signatures(clean)
rows=[(k,int(a)) for k,a,_ in list(csv.reader(open('symbols.csv')))[1:]]
def chunks(f,name,ty,xs):
 parts=[]
 for i in range(0,len(xs),26):
  part=name+str(i)
  print(f'private def {part} : List ({ty}) := [\n  '+',\n  '.join(xs[i:i+26])+']',file=f)
  parts.append(part)
 print(f'def {name} := '+ ' ++ '.join(parts),file=f)
head='''namespace JsProof.JSCert.Concrete
open Objects Values
set_option maxHeartbeats 5000000
'''
end='end JsProof.JSCert.Concrete'
init='\n'.join(clean('JsInit.v'))
defs={k:' '.join(v.split()) for k,v in re.findall(r'^Definition (\w+).*?:=(.*?)(?=\.\s*(?:\n|$))',init,re.S|re.M)}
errors=dict(eval='EvalError',range='RangeError',ref='ReferenceError',syntax='SyntaxError',type='TypeError',uri='URIError')
heap={}
for line in init.splitlines():
 if 'Heap.write h ' not in line:continue
 a,b=re.search(r'Heap.write h (\([^)]*\)|\w+) (\([^)]*\)|\w+) in',line).groups()
 ne=re.search('native_error_(eval|range|ref|syntax|type|uri)',b)
 if ne:
  suffix='_proto' if 'proto' in b else ''
  heap['prealloc_native_error'+suffix+'_'+ne[1]]=(defs['object_prealloc_native_error'+suffix],ne[1])
 else:heap[a]=(defs[b],None)
allpre=sorted(set(heap)|set(re.findall(r'\bprealloc_\w+',init)) - {'prealloc_native_error','prealloc_native_error_proto'})
def val(x,ne):
 if x.startswith('(value_object'):x=x.split()[1][:-1]
 if x.startswith('native_error_'):x='prealloc_'+x
 if x.startswith('(prealloc_'):x=x.split()[0][1:]+'_'+ne
 if x.startswith('prealloc_'):
  assert x in allpre,x
  return 'pre '+quote(x)
 if x.startswith('(prim_string'):return 'text '+x[13:-1]
 if x=='(string_of_native_error ne)':return 'text '+quote(errors[ne])
 if x.isdigit():return 'num (.ofNat '+x+')'
 return {'JsNumber.nan':'num .nan','JsNumber.zero':'num .posZero','JsNumber.infinity':'num .posInfinity','JsNumber.neg_infinity':'num .negInfinity','undef':'undef','JsNumber.max_value':'num (.ofBits 0x7fefffffffffffff)','JsNumber.min_value':'num (.ofBits 1)','JsNumber.pi':'num (.ofBits 0x400921fb54442d18)','JsNumber.e':'num (.ofBits 0x4005bf0a8b145769)','JsNumber.ln2':'num (.ofBits 0x3fe62e42fefa39ef)','false':'no','""':'text ""','null':'nullV'}[x]
with open('JInitial.lean','w') as f:
 def p(x):print(x,file=f)
 p('import JStore\n'+head)
 chunks(f,'preNames','String',list(map(quote,allpre)))
 p('''def pre (name : String) : T :=
  let i := preNames.idxOf name
  if i < preNames.length then loc i else .fault name
def builtin (proto cls : T) (props : List (String × T × Bool)) :=
  props.foldl (fun o (k,v,b) =>
    match text k,v with
    | .val (.primitive (.text u)),.val x => modify o (fun a => a.put (.string u) (.data x b false b))
    | _,_ => T.fault k) (newObject proto cls)
def nativeFn (l : T) (ctor : Bool) (o : T) :=
  setSlots o [("object_call_",present (.node "call_prealloc" [l])),
    ("object_construct_",if ctor then present (.node "construct_prealloc" [l]) else absent),
    ("object_has_instance_",if ctor then present (atom "builtin_has_instance_function") else absent)]
''')
 entries=[]
 for i,(k,(body,ne)) in enumerate(heap.items()):
  if k=='prealloc_global':body=defs['object_prealloc_global_properties']
  props=[]
  for mode,key,v in re.findall(r'write_(constant|native) P ("[^"]+") (.*?) in',body):
   props.append('('+key+', '+val(v,ne)+', '+str(mode=='native').lower()+')')
  fn=re.search(r'object_create_prealloc_(call|constructor) (\([^)]*\)|\w+) (\d+)',body)
  if fn:
   proto='pre "prealloc_function_proto"';cls='Function'
   props.append('("length", num (.ofNat '+fn[3]+'), false)')
  elif k=='prealloc_global':proto='pre "prealloc_object_proto"';cls='Global'
  else:
   a,cls=re.search(r'object_create_builtin (\w+) "(\w+)"',body).groups()
   proto=val(a,ne)
  if k=='prealloc_function_proto':props.append('("length", num .posZero, false)')
  o='builtin ('+proto+') (text "'+cls+'") ['+', '.join(props)+']'
  if fn or k=='prealloc_function_proto':o='nativeFn ('+(val(fn[2],ne) if fn else 'pre "prealloc_function_proto"')+') '+str(bool(fn and fn[1]=='constructor')).lower()+' ('+o+')'
  if 'object_with_primitive_value' in body:o='setSlot ('+o+') "object_prim_value_" (present ('+val(body.split()[-1],ne)+'))'
  if k=='prealloc_throw_type_error':o='modify (setSlots ('+o+') [("object_scope_",present rootLex),("object_formal_parameters_",present nilV)]) (fun a => {a with extensible := false})'
  p('private def initial'+str(i)+' := '+o)
  entries.append('pair (pre "'+k+'") initial'+str(i))
 chunks(f,'initialObjects','T',entries)
 p('''def initial := T.node "state" [ls initialObjects,ls [pair globalEnv (envObj (pre "prealloc_global") no)],.z 1]
'''+end)
out={}
for line in clean('JsPrettyInterm.v')[881:1596]:
 if not line.strip().startswith('|'):continue
 left,right=map(str.strip,line.strip()[1:].split('=>'))
 k,*args=left.split()
 if k=='stat_expr_1':out[k]=(0,True);continue
 if right=='None':continue
 assert right in ('Some o','out_of_specret y'),line
 out[k]=(args.index(right[-1]),right.endswith('y'))
with open('JOut.lean','w') as f:
 print('import JData\n'+head,file=f)
 chunks(f,'outPositions','String × Nat × Bool',['('+quote(k)+', '+str(i)+', '+str(b).lower()+')' for k,(i,b) in out.items()])
 print(end,file=f)
print(len(heap),len(allpre),len(out))
from collections import defaultdict,Counter
handlers=defaultdict(list)
for name in ['JNumbers','JFields','JStore','JControl','JSyntaxOps']:
 for i,line in enumerate(Path(name+'.lean').read_text().splitlines(),1):
  line=line.replace('.node "eqSection" [x]',"predicate")
  for k,args in re.findall(r'\| "([^"]+)", \[([^\]]*)\]',line):
   handlers[k,1+args.count(',') if args else 0].append(name+':'+str(i))
enums={}
for line in clean('JsSyntax.v'):
 m=re.match('Inductive (\\w+)',line)
 if m:category=m[1]
 m=re.fullmatch(r'\s*\|\s*(\w+)\s*\.?\s*',line)
 if m:enums[m[1]]=category
constructors={k:(len(v)-1,v[-1]) for k,v in sig.items() if re.fullmatch(r'[\w ]+',v[-1]) and not v[-1].startswith(('abort','search_','arguments'))}
constructors.update({k:(0,v) for k,v in enums.items()})
tags={',':(2,'pair'),'Some':(1,'option'),'None':(0,'option'),'eqSection':(1,'predicate'),'int':(0,'Type'),'value':(0,'Type'),'JsNumber.add':(0,'fn')}
for k in ['preftype_number','preftype_string']:constructors[k]=(0,'preftype')
catalog=[];strings=[];count=Counter()
with open('operations.csv','w') as f:
 w=csv.writer(f);w.writerow(['symbol','arity','route','implementation'])
 for k,a in rows:
  if (k,a) in handlers:r='compute';where=' '.join(handlers[k,a])
  elif k.startswith('"') and a==0:r='text';strings.append('('+quote(k)+', '+k+')');where='text'
  elif k in allpre and a==0:r='pre';where='JInitial'
  elif k in constructors and a==constructors[k][0]:r='node';where=constructors[k][1]
  elif (k in tags and a==tags[k][0]) or (not a and (k.startswith('object_') and k.endswith('_') or k.startswith('spec_to_'))):
   r='node';where=tags.get(k,(0,'selector' if k.startswith('object_') else 'fn'))[1]
   if k not in constructors:constructors[k]=(a,where)
  else:raise ValueError((k,a))
  count[r]+=1;w.writerow([k,a,r,where])
  catalog.append('('+quote(k)+', '+str(a)+', '+quote(r)+')')
assert len(rows)==len(set(rows))==1020
with open('JCatalog.lean','w') as f:
 print('import JData\n'+head,file=f)
 chunks(f,'catalog','String × Nat × String',catalog)
 chunks(f,'literals','String × String',strings)
 chunks(f,'forms','String × Nat × String',['('+quote(k)+', '+str(a)+', '+quote(t)+')' for k,(a,t) in sorted(constructors.items())])
 print(end,file=f)
print(count)
with open('JSpecialize.lean','w') as f:
 print('import JConcrete\nimport JIntro\nopen JsProof.JSCert JsProof.JSCert.Concrete',file=f)
 for row in csv.DictReader(open('rules.csv')):
  print('#check (Derives.'+row['constructor']+' (m := model {}))',file=f)
