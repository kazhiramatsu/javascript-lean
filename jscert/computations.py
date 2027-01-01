from total import *
from collections import defaultdict
pfs=defaultdict(list)
manifest=[]
def make(r):
 fn,k,n,j,t,b,f,xs=params(r)
 group=rows[j]['implementation'].split(':')[0][1:]
 if k=='++' and fn!='alt3': group='Control'
 ts=r['arguments'].split(';');ty=r['result']
 extra='';rw=[]
 def hyp(s):
  nonlocal extra
  extra+=' ('+s+')'
 def form(i,typ,val):
  for a in typ.split(','):
   if a:hyp(a.replace('!',str(i)))
  hyp(f'e{i} : x{i}.val = '+val.replace('!',str(i)))
  rw.append('e'+str(i))
 def basic(i):
  z=ts[i]
  a={'int':('u! : Int','.z u!'),'number':('u! : Number','num u!'),'string':('u! : List Nat','units u!'),'bool':('u! : Bool','flag u!'),'prim':('u! : Datum','.val (.primitive u!)'),'value':('u! : Objects.Value','.val u!'),'attributes':('u! : Objects.Descriptor','.attr u!'),'descriptor':('u! : Objects.Properties.Fields','.fields u!'),'attributes_data':('v! : Objects.Value,w! b! c! : Bool','.attr (.data v! w! b! c!)'),'attributes_accessor':('g! s! : Option Nat,b! c! : Bool','.attr (.accessor g! s! b! c!)')}
  form(i,*a[z[3:]])
 def prove(s):
  pre=prefix(r,extra)
  # Match the outer option constructor first. Reducing .ok on a symbolic
  # fold over setSlots can otherwise cause a large definitional comparison.
  if s.startswith('exact (obj.slots '):
   s='refine picked ('+s.removeprefix('exact ')+') ?_\nrfl'
  if rw:pre+='  rw ['+', '.join(rw)+']\n'
  if group=='Fields' and 'getD _' in s:
   term=s.split('change ((')[1].split(').getD _')[0]
   rhs=term.split('some (T.')[-1].replace('z0','y0').replace('z1','y1').replace('z2','y2').replace('z3','y3').replace('z4','y4').replace('z5','y5')
   if k=='attributes_accessor_intro':rhs=rhs.replace('accessor a b ','accessor g s ')
   args=xs.replace('x0.val','.fields u0') if k.startswith('descriptor_with_') else xs
   ss=s.split('simp [')[1].split(',T.ok')[0]
   s=f'have hn : numeric {q(k)} {args} = none := by rfl\nhave hd : descriptors {q(k)} {args} = some (T.{rhs} := by\n  change ({term}) = _\n  simp [{ss}]\nunfold compute\nrw [hn,hd]\nchange (T.{"attr" if k=="attributes_accessor_intro" else "fields"} _).ok = true\nsimp [T.ok]'
  pfs[group].append(pre+'  '+s.replace('\n','\n  ')+'\n')
  manifest.append([k,n,fn,group,extra or '-'])
 def con(tag='val'):prove('change (T.'+tag+' _).ok = true\nsimp [T.ok]')
 def at(i,j):
  hyp(f'len{i} : {j} < x{i}.val.args.length')
  return f'(okAt h{i} len{i})'
 if group=='Numbers':
  if k in ['type_of']:return prove('exact goodAtom _')
  if k in ('strict_equality_test','equality_test_for_same_type'):return con()
  if k=='convert_value_to_boolean':
   basic(0);hyp('js : ∀ i, u0 ≠ .symbol i')
   return prove('cases u0 with\n| primitive d => change (flag d.truth).ok = true; simp [flag,T.ok]\n| object i => change yes.ok = true; simp [yes,flag,T.ok]\n| symbol i => exact False.elim (js i rfl)')
  for i in range(n):basic(i)
  if k in ('JsNumber.to_string','convert_prim_to_string','convert_bool_to_string'):return prove('exact goodString '+{'convert_bool_to_string':'(.flag u0)','JsNumber.to_string':'(.number u0)','convert_prim_to_string':'u0'}[k])
  if k=='inequality_test_primitive':return prove('have hh := okComparison ((toNum u0).lessThan (toNum u1))\ncases u0 <;> cases u1 <;> first | (change (flag _).ok = true; simp [flag,T.ok]) | exact hh')
  return con('z' if ty=='.t_int' else 'val')
 if group=='Fields':
  if k in ['attributes_data_of','attributes_accessor_of','full_descriptor_some']:return prove('exact h0')
  if k=='attributes_accessor_intro':
   hyp('g s : Option Nat');hyp('gok : x0.val.acc? = some g');hyp('sok : x1.val.acc? = some s')
   return prove('change ((x0.val.acc?.bind fun a => x1.val.acc?.bind fun b => some (T.attr (.accessor a b (x2.val == yes) (x3.val == yes)))).getD _).ok = true\nsimp [gok,sok,T.ok]')
  if k.startswith('descriptor_with_') or k=='descriptor_intro':
   offset=0 if n==6 else 1
   if offset:basic(0)
   specs=['value','bool','acc','acc','bool','bool'] if n==6 else [{'get':'acc','set':'acc','value':'value'}.get(k.split('_')[-1],'bool')]
   fields=['value','writable','getter','setter','enumerable','configurable'] if n==6 else [{'get':'getter','set':'setter'}.get(k.split('_')[-1],k.split('_')[-1])]
   ss='';hh=[]
   for i,v in enumerate(specs,offset):
    a={'value':'Objects.Value','bool':'Bool','acc':'(Option Nat)'}[v]
    hyp(f'y{i} : Option {a}');read=f'readOpt T.{v}? x{i}.val'
    hyp(f'r{i} : {read} = some y{i}');hh.append('r'+str(i));ss+=f'({read}).bind fun z{i} => '
   zz=', '.join(f'{v} := z{i}' for i,v in enumerate(fields,offset))
   return prove('change (('+ss+'some (T.fields {'+('u0 with ' if offset else '')+zz+'})).getD _).ok = true\nsimp ['+', '.join(hh)+',T.ok]')
  for i in range(n):
   if ts[i]!='.t_bool':basic(i)
  if k in ['attributes_accessor_get','attributes_accessor_set']:return prove('exact goodAcc _')
  if k in ['descriptor_value','descriptor_writable']:return prove('exact '+('okOptVal' if k=='descriptor_value' else 'okOptBool')+' _')
  return con('val' if ty in ('.t_bool','.t_value') else 'fields' if ty=='.t_descriptor' else 'attr')
 if group=='Control':
  if k in ['res_value','res_type']:return prove('exact '+at(0,int(k=='res_value')))
  if k=='res_overwrite_value_if_empty':return prove('change (if x1.val.atN 1 == emptyRV then x1.val.replaceAt 1 x0.val else x1.val).ok = true\nsplit\n· exact setOK 1 h1 h0\n· exact h1')
  if k.startswith('res_') and k!='res_label_in':
   if k=='res_intro':return prove('change (T.node "res" [x0.val,asVal x1.val,x2.val]).ok = true\nsimp [T.ok,h0,goodAs h1,h2]')
   return prove('exact goodResult _ '+('h0' if k in ['res_normal','res_return','res_throw'] else '(goodAtom _)')+' '+('h0' if k in ['res_break','res_continue'] else '(goodAtom _)'))
  if k.startswith('out_of_ext_'):
   hyp('pos : Positions x0.val');return prove('exact outOk h0 pos')
  if k in ['ret','dret','specret_val','vret','out_ter','out_void','spec_to_primitive_auto']:
   arg={'out_void':'result "normal"','out_ter':'normal x1.val','vret':'asVal x1.val','spec_to_primitive_auto':'absent'}.get(k,'x1.val')
   tag='out_ter' if k.startswith('out') else 'spec_to_primitive' if k=='spec_to_primitive_auto' else 'specret_val'
   hh={'out_void':'goodResult "normal" (x:=emptyRV) (l:=emptyLab) (goodAtom _) (goodAtom _)','out_ter':'okNormal h1','vret':'goodAs h1','spec_to_primitive_auto':'absent,goodAtom'}.get(k,'h1')
   return prove(f'change (T.node "{tag}" [x0.val,{arg}]).ok = true\nsimp [T.ok,h0,{hh}]')
  if k.startswith(('prim_','value_','resvalue_')) and n and k!='resvalue_is_ref':return prove('exact goodAs h0')
  if k in ['%Z','%string']:return prove('exact h0')
  if k in ['++','LibList.append']:
   for i in range(2):form(i,'u! : List T','ls u!')
   return prove('rw [e0] at h0; rw [e1] at h1\nchange (ls (u0 ++ u1)).ok = true\nsimp only [ls,T.ok,List.all_append,h0,h1] at *\nrw [h0,h1]; rfl'.replace(',h0,h1',''))
  if k in ['::','&']:
   args='x0.val :: x1.val.args' if k=='::' else 'x0.val.args ++ [x1.val]'
   return prove('change (ls ('+args+')).ok = true\nsimp [ls,T.ok,goodArgs h1,goodArgs h0,h0,h1]'.replace('goodArgs h1,goodArgs h0,h0,h1','goodArgs h1,h0' if k=='::' else 'goodArgs h0,h1'))
  if k=='Forall':form(0,'p : T','.node "eqSection" [p]')
  if k=='ZNth':basic(0)
  if k=='unsome_default':
   hyp('presentArg : ¬ (x1.val == absent) = true → 0 < x1.val.args.length')
   return prove('change (x1.val.orElseV x0.val).ok = true\nunfold T.orElseV\nsplit\n· exact h0\n· rename_i h; exact okAt h1 (presentArg h)')
  if k in ['other_preftypes','nil']:return prove('exact goodAtom _')
  if k=='apply':
   if n==3:
    basic(1);basic(2)
    hyp('hk : x0.val.tag ∈ '+('bitFns ++ shifts' if fn=='alt2' else '"JsNumber.add" :: maths'))
    return prove('exact '+('bitsOK' if fn=='alt2' else 'mathOK')+' hk _ _')
   if fn=='apply_2':
    basic(1);form(0,'key : String','atom key');hyp('hk : key ∈ ["add_one","sub_one"]');return prove('exact unaryOK hk u1')
   basic(1);form(0,'key : String','atom key');hyp('hk : key ∈ unaryFns');return prove('exact convOK hk u1')
  return con('z' if ty=='.t_int' else 'val')
 if group=='Store':
  if k=='object_property':
   basic(2);return prove('exact propertyOK _ _ _ _')
  if k=='object_set_property':basic(2);basic(3)
  if k=='object_rem_property':basic(2)
  if k.startswith('object_properties_'):return prove('exact ownKeysOK x0.val x1.val x2.val '+('true' if 'enumerable' in k else 'false'))
  if k=='object_new':return prove('exact (newOK x0.val h1).clean')
  if k=='object_alloc':
   form(0,'objs env : T,i : Int','.node "state" [objs,env,.z i]')
   return prove('rw [e0] at h0\nchange (pair (loc (i.toNat+65536)) (store ((T.node "state" [objs,env,.z i]).replaceAt 2 (.z (i+1))) (loc (i.toNat+65536)) x1.val)).ok = true\nhave hs := setOK 2 h0 (v:=.z (i+1)) (by simp [T.ok])\nhave hl : (loc (i.toNat+65536)).ok = true := by simp [loc,T.ok]\nhave hu := storeOK hs hl h1 (by decide +revert)\nsimp [pair,T.ok,hu,hl]'.replace('by decide +revert','by simp [T.replaceAt,T.args]'))
  if k in ['object_write','env_record_write']:
   hyp('len : '+str(int(k.startswith('env')))+' < x0.val.args.length')
   return prove('exact '+('storeOK' if k=='object_write' else 'envWriteOK')+' h0 h1 h2 len')
  if k=='env_record_write_decl_env':
   hyp('len : 1 < x0.val.args.length');hyp('mapped : Mapped (x0.val.atN 1)');hyp('decl : (getKey (x0.val.atN 1) x1.val).tag = "env_record_decl" → 0 < (getKey (x0.val.atN 1) x1.val).args.length')
   return prove('exact writeDeclOK h0 h1 h2 h3 h4 len mapped decl')
  if k=='decl_env_record_rem':return prove('exact okRemove h0 x1.val')
  if k.startswith('lexical_env_alloc'):
   hyp('len : 2 < x0.val.args.length');hyp('i : Int');hyp('next : x0.val.atN 2 = .z i')
   if n==2:return prove('exact allocOK h0 h1 (e:=envDecl nilV) (by simp [envDecl,T.ok,nilV,goodAtom]) len next')
   return prove('exact allocOK h0 h1 (e:=envObj x2.val x3.val) (by simp [envObj,T.ok,h2,h3]) len next')
  if k.startswith('object_') and n==1:
   hyp('obj : IsObj x0.val');hyp('mapped : Mapped (x0.val.atN 2)')
   return prove('exact slotOK obj mapped '+q(k))
  if k=='object_set_class':return prove('exact setOK 1 h0 h1')
  if k in ['object_set_proto','object_set_extensible','object_with_extension']:
   hyp('obj : IsObj x0.val')
   return prove('exact (obj.modified _).clean')
  if k.startswith(('object_with_','object_for_')):
   hyp('obj : IsObj x0.val')
   if n==2:
    key={'object_with_primitive_value':'prim_value','object_for_array':'define_own_prop','object_with_get':'get','object_with_get_own_property':'get_own_prop'}[k]
    return prove('exact (obj.slotSet "object_'+key+'_" '+(' (v:=present x1.val) (by simp [present,T.ok,h1])' if key=='prim_value' else 'h1')+').clean')
   fields={4:['construct','call','has_instance'],6:['parameter_map','get','get_own_prop','define_own_prop','delete'],8:['scope','formal_parameters','code','target_function','bound_this','bound_args','parameter_map']}[n]
   items=', '.join('("object_'+a+'_",'+('present ' if n==6 and i==1 else '')+f'x{i}.val)' for i,a in enumerate(fields,1))
   return prove('exact (obj.slots ['+items+'] (by simp ['+('present,T.ok,' if n==6 else '')+', '.join('h'+str(i) for i in range(1,n))+'])).clean')
  if k=='execution_ctx_with_lex':return prove('exact setOK 0 h0 h1')
  if k=='execution_ctx_with_lex_same':return prove('exact setOK 1 (setOK 0 h0 h1) h1')
  if k=='spec_identifier_resolution':
   hyp('len : 3 < x0.val.args.length')
   return prove('change (T.node "spec_lexical_env_get_identifier_ref" [x0.val.atN 0,x1.val,x0.val.atN 3]).ok = true\nsimp [T.ok,okAt h0 len,okAt h0 (i:=0) (by omega),h1]')
  if k=='execution_ctx_intro_same':return prove('change (ctx x0.val x0.val x1.val x2.val).ok = true\nsimp [ctx,T.ok,h0,h1,h2]')
  if k.startswith('ref_create_'):return prove('change (T.node "ref" [.node _ [x0.val],x1.val,x2.val]).ok = true\nsimp [T.ok,h0,h1,h2]')
  if k=='mutability_of_bool':return prove('exact goodAtom _')
  if k=='env_loc_global_env_record':return con('z')
  for i,nm in enumerate(['lexical_env','variable_env','this_binding','strict']):
   if k=='execution_ctx_'+nm:return prove('exact '+at(0,i))
  if k in ['ref_base','ref_name','ref_strict']:return prove('exact '+at(0,['ref_base','ref_name','ref_strict'].index(k)))
  return con()
 if group=='SyntaxOps':
  if k=='state_initial':return prove('exact initial_ok')
  if k=='execution_ctx_initial':return prove('change (ctx rootLex rootLex (pre "prealloc_global") x0.val).ok = true\nhave g := preOk "prealloc_global" (by decide +kernel)\nsimp [ctx,rootLex,ls,globalEnv,T.ok,g,h0]')
  if k.startswith('prealloc_native'):
   hyp('key : String');hyp('e : x0.val = atom key');hyp('native : key ∈ ["native_error_eval","native_error_ref","native_error_range","native_error_syntax","native_error_type","native_error_uri"]')
   expr='"prealloc_" ++ key' if k=='prealloc_native_error' else '"prealloc_native_error_proto_" ++ (key.drop 13).toString'
   return prove('rw [e]\napply preOk ('+expr+')\n'+('rw [dropFast]\n' if k.endswith('proto') else '')+'simp at native\nrcases native with h|h|h|h|h|h <;> subst key <;> decide +kernel')
  if k=='add_infos_prog':return prove('exact annotateOk x0.val [] x1.val h0 rfl h1')
  if k=='prog_vardecl':
   hyp('shape : VarShape x0.val')
   return prove('change (ls (collectVars x0.val)).ok = true\nsimp only [ls,T.ok]; exact varsOK _ h0 shape')
  if k=='prog_funcdecl':
   hyp('len : 1 < x0.val.args.length')
   return prove('exact funcsOK h0 len')
  if k=='funcbody_is_strict':
   hyp('nested : 0 < (x0.val.atN 0).args.length')
   return prove('exact okAt '+at(0,0)+' nested')
  if k=='string_of_propname':
   hyp('d : Datum');hyp('prop : x0.val.atN 0 = .val (.primitive d)')
   return prove('have he : syntaxOps {} "string_of_propname" [x0.val] = some (toStr d) := by\n  change (match x0.val.atN 0 with | .val (.primitive a) => some (toStr a) | _ => none) = _\n  rw [prop]\n'+''.join('have h'+str(i+1)+' : '+z+' "string_of_propname" [x0.val] = none := by rfl\n' for i,z in enumerate(['numeric','descriptors','heapOps','refs','control','operators']))+'unfold compute\nrw [h1,h2,h3,h4,h5,h6,he]\nexact goodString d')
  if k=='convert_literal_to_prim':
   hyp('payload : ¬ (x0.val.tag == "literal_null") = true → 0 < x0.val.args.length')
   return prove('change (if x0.val.tag == "literal_null" then nullV else asVal (x0.val.atN 0)).ok = true\nsplit\n· simp [nullV,T.ok]\n· rename_i h; exact goodAs (okAt h0 (payload h))')
  if k in ['prog_intro_strictness','funcdecl_name','funcbody_prog','funcdecl_parameters','funcdecl_body']:return prove('exact '+at(0,{'funcdecl_parameters':1,'funcdecl_body':2}.get(k,0)))
  return con()
 return False
for r in typed:
 if r['function']!='elaborated' and params(r)[4]=='compute':make(r)
for group,pfs1 in pfs.items():
 Path('JProof'+group+'.lean').write_text(imports+'import JSyntaxProof\n'+ns+'open Values Objects\n'+('''private theorem picked {z : T} {w : Option T} {k : String}
    (ok : z.ok = true) (route : w = some z) : (w.getD (.fault k)).ok = true := by
  rw [route]
  exact ok
''' if group=='Store' else '')+('theorem dropFast (s : String) : (s.drop 13).toString = String.ofList (s.toList.drop 13) := by\n  change (s.drop 13).copy = _\n  rw [← String.toList_copy_drop, String.ofList_toList]\n' if group=='SyntaxOps' else '')+''.join(pfs1)+end)
print(len(manifest))
special={'int':'int','value':'value','@nil':'nil_explicit','@specret_out':'abnormal','asType':'asType'}
index={fn:(group,extra) for k,n,fn,group,extra in manifest}
modules=['JProof'+g for g in pfs]+['JBoundary','JStatic']
positions={}
for m in modules:
 for i,line in enumerate(Path(m+'.lean').read_text().splitlines(),1):
  if line.startswith('theorem total_'):
   name=line.split()[1]
   assert name not in positions
   positions[name]=(m,i,line)
assert len(positions)==len(typed)==1024
with open('totality.csv','w',newline='') as out,open('JTotalAudit.lean','w') as au:
 for m in modules: print('import '+m,file=au)
 w=csv.writer(out)
 w.writerow(list(typed[0])+['route','domain','module','lean_line','theorem','statement'])
 for r in typed:
  k,n,fn=r['symbol'],int(r['arity']),r['function']
  t='total_'+(special[k] if fn=='elaborated' else fn)
  m,i,line=positions.pop(t)
  cat='elaboration' if fn=='elaborated' else 'shape' if index.get(fn,('','-'))[1]!='-' else 'clean'
  w.writerow(list(r.values())+[lookup[k,n][1],cat,m,i,t,line.split(' := by')[0]])
  print('#print axioms JsProof.JSCert.Typed.Total.'+t,file=au)
 for t in ['accept_iff','success_unique','parseAny','invalidAccessor','makeAccessor','initial_ok']:
  print('#print axioms JsProof.JSCert.Typed.Total.'+t,file=au)
assert not positions
returns={line.split()[1]:line.rsplit(' : E ',1)[1].split(' :=')[0] for line in Path('JFunctions.lean').read_text().splitlines() if line.startswith('def ') and ' : E ' in line}
with open('JChecked.lean','w') as f:
 for m in modules:print('import '+m,file=f)
 print(ns+'open Objects Values\nnamespace Checked',file=f)
 for r in typed:
  if r['function']=='elaborated':continue
  fn,k,n,j,t,b,fun,xs=params(r)
  extra=index.get(fn,('','-'))[1]
  if extra=='-':extra=''
  args=re.findall(r'\(([\w ]+) : ',extra)
  assert len(args)==extra.count(' : '),(fn,extra)
  params1=defs[fn].replace(' : E ',' : Clean ')+re.sub(r'(x\d+)\.val',r'\1.val.val',extra)
  call=re.sub(r'\bx\d+\b',lambda m:m[0]+'.val',fun[1:-1])
  proof=call.replace('@F.','@total_')+''.join(f' x{i}.property' for i in range(n))+''.join(' '+a for a in args)
  print(f'def {fn}{params1} : Clean {returns[fn]} :=\n  ⟨{call}, ({proof}).2⟩',file=f)
 print('end Checked\n'+end,file=f)
with open('JCheckedAudit.lean','w') as f:
 print('import JUse',file=f)
 for r in typed:
  if r['function']!='elaborated': print('#print axioms JsProof.JSCert.Typed.Total.Checked.'+r['function'],file=f)
 for n in ['rejected_iff','unrestricted_false','boolValueClean','descriptorExample','checkedAbnormal','emptyValues']:
  print('#print axioms JsProof.JSCert.Typed.Total.'+n,file=f)
