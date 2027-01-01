from tables import *
# Prefix notation for the small set of higher-order and polymorphic types
D={}
def add(keys,*ts):
 for k in keys.split():D[k,len(ts)-1]=list(ts)
def linespec(block):
 for line in block.strip().splitlines():
  if not line.strip():continue
  keys,ts=line.split(':',1);add(keys,*ts.split())
linespec('''
%Z abs JsNumber.modulo_32 JsNumber.int32_bitwise_not:int int
%string:string string
&:L:a a L:a
&& ||:bool bool bool
+ -:int int int
++ LibList.append:L:a L:a L:a
,:a b P:a:b
0 1 4294967295:int

< <= > >=:int int bool
Forall:Q:a L:a bool
JsNumber.add:math
JsNumber.infinity JsNumber.nan JsNumber.neg_infinity JsNumber.zero:number
JsNumber.neg convert_number_to_integer:number number
JsNumber.of_int:int number
JsNumber.to_int32 JsNumber.to_uint32:number int
JsNumber.to_string:number string
Mem:a L:a bool
None:O:a
Some:a O:a
String.append string_concat:string string string
String.length:string int
ZNth:int L:a a bool
abort:out bool
abrupt_res:res bool
add_infos_prog:bool prog prog
arguments_first_and_rest:L:value pairargs bool
arguments_from:L:value L:value bool
attributes_accessor_get attributes_accessor_set:attributes_accessor value
attributes_accessor_intro:value value bool bool attributes_accessor
attributes_accessor_of_attributes_data:attributes_data attributes_accessor
attributes_accessor_of_descriptor:descriptor attributes_accessor
attributes_change_accessor_on_non_configurable:attributes_accessor descriptor bool
attributes_change_data_on_non_configurable:attributes_data descriptor bool
attributes_change_enumerable_on_non_configurable:attributes descriptor bool
attributes_configurable attributes_enumerable attributes_is_data attributes_writable:attributes bool
attributes_data_intro:value bool bool bool attributes_data
attributes_data_intro_all_true attributes_data_intro_constant:value attributes_data
attributes_data_of_attributes_accessor:attributes_accessor attributes_data
attributes_data_of_descriptor:descriptor attributes_data
attributes_data_value:attributes_data value
attributes_data_with_value:attributes_data value attributes_data
attributes_data_with_writable:attributes_data bool attributes_data
attributes_data_writable:attributes_data bool
attributes_update:attributes descriptor attributes
attributes_with_configurable:attributes bool attributes
bitwise_op:binary_op bits bool
callable:state value O:call bool
convert_bool_to_string:bool string
convert_literal_to_prim:literal prim
convert_prim_to_number:prim number
convert_prim_to_string:prim string
convert_value_to_boolean:value bool
decl_env_record_binds:decl_env_record string mutability value bool
decl_env_record_indom:decl_env_record string bool
decl_env_record_rem:decl_env_record string decl_env_record
descriptor_contains:descriptor descriptor bool
descriptor_inconsistent descriptor_is_accessor descriptor_is_data descriptor_is_generic:descriptor bool
descriptor_intro:O:value O:bool O:value O:value O:bool O:bool descriptor
descriptor_intro_data:value bool bool bool descriptor
descriptor_intro_empty:descriptor
descriptor_of_attributes:attributes descriptor
descriptor_value:descriptor O:value
descriptor_writable:descriptor O:bool
descriptor_with_configurable descriptor_with_enumerable descriptor_with_writable:descriptor O:bool descriptor
descriptor_with_get descriptor_with_set descriptor_with_value:descriptor O:value descriptor
dret:state full_descriptor R:full_descriptor
env_loc_global_env_record:env_loc
env_record_binds:state env_loc env_record bool
env_record_write:state env_loc env_record state
env_record_write_decl_env:state env_loc string mutability value state
eqSection:a Q:a
equality_test_for_same_type:type value value bool
execution_ctx_initial:bool execution_ctx
execution_ctx_intro_same:lexical_env value bool execution_ctx
execution_ctx_lexical_env execution_ctx_variable_env:execution_ctx lexical_env
execution_ctx_strict:execution_ctx bool
execution_ctx_this_binding:execution_ctx value
execution_ctx_with_lex execution_ctx_with_lex_same:execution_ctx lexical_env execution_ctx
false true strictness_false strictness_true throw_true throw_false throw_irrelevant provide_this_true:bool
funcbody_empty funcbody_is_strict:funcbody bool
funcbody_prog:funcbody prog
funcdecl_body:funcdecl funcbody
funcdecl_name:funcdecl string
funcdecl_parameters:funcdecl L:string
implementation_prealloc:prealloc bool
inequality_op:binary_op bool bool bool
inequality_test_primitive:prim prim prim
is_callable:state value bool
is_syntactic_eval:expr bool
lazy_op:binary_op bool bool
length:L:a int
lexical_env_alloc_decl:state lexical_env envresult
lexical_env_alloc_object:state lexical_env object_loc bool envresult
method_of_preftype:preftype string
mutability_is_mutable:mutability bool
mutability_of_bool:bool mutability
neg negb:bool bool
nil:L:a
null undef:prim
object_alloc:state object objresult
object_binds:state object_loc object bool
object_class:state object_loc string bool
object_extensible:state object_loc bool bool
object_for_args_object:object object_loc builtin_get builtin_get_own_prop builtin_define_own_prop builtin_delete object
object_for_array:object builtin_define_own_prop object
object_heap_set_extensible:bool state object_loc state bool
object_method:M:a state object_loc a bool
object_new:value string object
object_prim_value object_proto:state object_loc value bool
object_properties_enumerable_keys_as_list object_properties_keys_as_list:state object_loc L:string bool
object_property:state object_loc string O:attributes bool
object_rem_property:state object_loc string state bool
object_set_class:object string object
object_set_extensible object_with_extension:object bool object
object_set_property:state object_loc string attributes state bool
object_set_proto object_with_primitive_value:object value object
object_with_details:object O:lexical_env optparams O:funcbody O:object_loc O:value optargs O:object_loc object
object_with_get:object builtin_get object
object_with_get_own_property:object builtin_get_own_prop object
object_with_invokation:object O:construct O:call O:builtin_has_instance object
object_write:state object_loc object state
other_preftypes:preftype preftype
out_void:state out
parse:string bool prog bool
prepost_op:unary_op unary bool bool
prepost_unary_op regular_unary_op:unary_op bool
prog_funcdecl:prog L:funcdecl
prog_intro_strictness:prog bool
prog_vardecl:prog L:string
puremath_op:binary_op math bool
ref_base:ref ref_base_type
ref_create_env_loc:env_loc string bool ref
ref_create_value:value string bool ref
ref_has_primitive_base ref_is_property ref_is_unresolvable ref_strict:ref bool
ref_is_env_record:ref env_loc bool
ref_is_value:ref value bool
ref_name:ref string
regular_binary_op:binary_op bool
res_break res_continue:label res
res_empty:res
res_intro:restype resvalue label res
res_label_in:res label_set bool
res_normal:resvalue res
res_overwrite_value_if_empty:resvalue res res
res_return res_throw:resvalue res
res_type:res restype
res_value:res resvalue
resvalue_is_ref:resvalue bool
ret specret_val:state a R:a
shift_op:binary_op bool bits bool
spec_function_get_error_case:state string value bool
spec_identifier_resolution:execution_ctx string S:ref
spec_to_primitive_auto:value ext_expr
state_initial:state
strict_equality_test:value value bool
string_of_propname:propname string
string_sub:string int int string
type_of:value type
typeof_value:state value string
unsome_default:a O:a a
value_viewable_as:string state value prim bool
vret:state value R:value
''')
add('::','a','L:a','L:a')
for t in ['expr','stat','prog','spec']:
 for k,r in [('abort_intercepted_','bool'),('out_of_ext_','O:out')]:add(k+t,'ext_'+t if t!='spec' else 'S:a',r)
for k,t in re.findall(r'(object_\w+_) : ([^;}]+)', '\n'.join(clean('JsSyntax.v'))):
 if (k,0) in rows:D[k,0]=['M:'+t.strip()]
 if (k,1) in rows:D[k,1]=['object',t.strip()]
def result(k):
 for p,r in [('spec_to_int32','int'),('spec_to_uint32','int'),('spec_convert_twice','(value * value)'),('spec_list_expr','list value'),('spec_to_descriptor','descriptor'),('spec_object_get','full_descriptor'),('spec_lexical','ref'),('spec_error','a'),('spec_args_obj','full_descriptor'),('spec_string_get','full_descriptor'),('spec_function_proto_apply','list value'),('spec_function_proto_bind','int'),('spec_call_array','string'),('spec_get_value','value'),('spec_expr_get_value','value')]:
  if k.startswith(p):return 'S:'+r
 raise ValueError(k)
for k,n in rows:
 if (k,n) in D:continue
 if k.startswith('"'):ty=['string']
 elif not n and k in allpre:ty=['prealloc']
 elif not n and k.startswith('spec_to_'):ty=['specfn' if k in ('spec_to_int32','spec_to_uint32') else 'conv']
 elif k in sig and len(sig[k])==n+1:
  ty=sig[k][:]
  if ty[-1]=='ext_spec':ty[-1]=result(k)
 elif n==0 and k in constructors:ty=[constructors[k][1]]
 elif k in ('apply','@nil','@specret_out','asType'):continue
 else:raise ValueError((k,n))
 D[k,n]=ty
# Correct the inconsistent intermediate type in defineProperties.
for (k,n),v in D.items():
 if k.startswith('spec_call_object_define_props_'):D[k,n]=[t.replace('attributes','descriptor') for t in v]
D['@specret_out',2]=['Type','out','R:a']
D['@nil',1]=['Type','L:value']
D['asType',2]=['a','Type','a']
D['apply',2]=['unary','number','number']
D['apply',3]=['math','number','number','number']
extra=[('apply',['conv','value','ext_expr']),('apply',['specfn','value','S:int']),('apply',['bits','int','int','int']),('++',['string']*3)]
aliases={'class_name':'string','prop_name':'string','strictness_flag':'bool','provide_this_flag':'bool','label_set':'list label','lexical_env':'list env_loc','propdefs':'list (propname * propbody)','pairargs':'(value * list value)','envresult':'(lexical_env * state)','objresult':'(object_loc * state)','optparams':'option (list string)','optargs':'option (list value)','(value -> ext_expr)':'conv','(value -> ext_spec)':'specfn','(number -> number)':'unary','(number -> number -> number)':'math','(int -> int -> int)':'bits'}
atoms=set()
def ty(t):
 t=t.strip()
 if t in aliases:return ty(aliases[t])
 if t in ['a','b']:return t
 if t.startswith('P:'):return '(.pair a b)'
 for k,v in [('L:','seq'),('list ','seq'),('option ','opt'),('O:','opt'),('Q:','predicate'),('M:','slot'),('S:','request'),('R:','reply'),('specret ','reply')]:
  if t.startswith(k):return '(.'+v+' '+ty(t[len(k):])+')'
 if t.startswith('(') and t.endswith(')'):
  t=t[1:-1]
  if '*' in t:return '(.pair '+' '.join(map(ty,t.split('*')))+')'
  return ty(t)
 assert re.fullmatch(r'\w+',t),t
 atoms.add(t);return '.t_'+t
def name(k,n):
 if k.startswith('"'):return 'lit'+str(rows.index((k,n)))
 return re.sub('[^a-zA-Z0-9_\x27]','_',k)+'_'+str(n) if k[0].isalpha() else 'sym'+str(rows.index((k,n)))
links={(k,n):name(k,n) for k,n in rows}
ops=[(links[k,n],k,v) for (k,n),v in D.items()]+[('alt'+str(i),k,v) for i,(k,v) in enumerate(extra)]
assert len({f for f,k,v in ops})==len(ops)
ops=[(f,k,list(map(ty,v))) for f,k,v in ops if k not in ('asType','@nil','@specret_out','value','int')]
src=Path('JRules.lean').read_text()
for t in set(re.findall('B m "([^"]+)"',src))-{'ext_spec','specret T'}:ty(t)
ns='namespace JsProof.JSCert.Typed\nopen Concrete\nset_option maxHeartbeats 0\nset_option maxRecDepth 6000\n'
end='end JsProof.JSCert.Typed\n'
def params(ts):
 vs=[v for v in 'ab' if re.search(r'\b'+v+r'\b',' '.join(ts))]
 return (' {'+' '.join(vs)+' : Ty}' if vs else '')
with open('JTypes.lean','w') as f:
 def p(s):print(s,file=f)
 p('import JConcrete\n'+ns+'inductive Ty where')
 for t in sorted(atoms):p('  | t_'+t)
 p('''  | seq (x : Ty)
  | opt (x : Ty)
  | pair (x y : Ty)
  | slot (x : Ty)
  | predicate (x : Ty)
  | request (x : Ty)
  | reply (x : Ty)
''')
 for i in range(0,len(ops),32):
  p('inductive Sign'+str(i//32)+' : String → List Ty → Ty → Prop where')
  for fn,k,ts in ops[i:i+32]:p('  | '+fn+params(ts)+' : Sign'+str(i//32)+' '+quote(k)+' ['+', '.join(ts[:-1])+'] '+ts[-1])
 p('inductive Signature : String → List Ty → Ty → Prop where')
 for i in range(0,len(ops),32):p(f'  | group{i//32} : Sign{i//32} k ts t → Signature k ts t')
 p('''mutual
  inductive Has : Ty → T → Prop where
    | apply {ts t k xs} : Signature k ts t → Args ts xs → Has t (op {} k xs)
    | abnormal (r : Ty) : Has .t_out o → Has (.reply r) (.node "specret_out" [o])
    | emptyEnv : Has .t_decl_env_record nilV
    | first : Has (.pair a b) (.node "," [x,y]) → Has a x
    | second : Has (.pair a b) (.node "," [x,y]) → Has b y
    | unbox : Has (.opt a) (.node "Some" [x]) → Has a x
    | member : Has (.seq a) (.node "list" xs) → x ∈ xs → Has a x
    | readObj : Has .t_state s → Has .t_object_loc l → (getObj s l).ok = true → Has .t_object (getObj s l)
    | readEnv : Has .t_state s → Has .t_env_loc l → getKey (s.atN 1) l ≠ absent → Has .t_env_record (getKey (s.atN 1) l)
    | declPart : Has .t_env_record (.node "env_record_decl" [d]) → Has .t_decl_env_record d
    | objPart : Has .t_env_record (.node "env_record_object" [l,b]) → Has .t_object_loc l
    | objectUpdate : Has .t_object (.node "object" [.obj o,c,m]) → Has .t_string (units k) →
        Has .t_attributes (.attr d) → Has .t_object (.node "object" [.obj (o.put (.string k) d),c,m])
    | objectRemove : Has .t_object (.node "object" [.obj o,c,m]) → Has .t_string (units k) →
        Has .t_object (.node "object" [.obj (o.erase (.string k)),c,m])
    | own : Has .t_object (.node "object" [.obj o,c,m]) → o.own (.string k) = some d → Has .t_attributes (.attr d)
    | statForIn : Has (.seq .t_label) l → Has .t_expr a → Has .t_expr b → Has .t_stat t →
        Has .t_stat (.node "stat_for_in" [l,a,b,t])
    | statForInVar : Has (.seq .t_label) l → Has .t_string a → Has (.opt .t_expr) b → Has .t_expr e → Has .t_stat t →
        Has .t_stat (.node "stat_for_in_var" [l,a,b,e,t])
    | nondeletable : Has .t_mutability (atom "mutability_nondeletable")
    | name : Has .t_string x → Has .t_propname (.node "propname_identifier" [x])
    | stringName : Has .t_string x → Has .t_propname (.node "propname_string" [x])
    | numberName : Has .t_number x → Has .t_propname (.node "propname_number" [x])
    | returnType : Has .t_restype (atom "restype_return")
    | diverge : Has .t_out (atom "out_div")
    | native (s : String) : s ∈ ["uri","eval"] → Has .t_native_error (atom ("native_error_" ++ s))
    | allocated (i : Nat) : i < preNames.length → Has .t_prealloc (loc i)
    | integer (i : Int) : Has .t_int (.z i)
    | number (n : Values.Number) : Has .t_number (num n)
    | utf16 (u : List Nat) : (∀ n ∈ u, n < 65536) → Has .t_string (units u)
    | objectId (i : Nat) : Has .t_object_loc (loc i)
    | envId (i : Nat) : Has .t_env_loc (.z i)
    | fields (d : Objects.Properties.Fields) : Has .t_descriptor (.fields d)
    | data (v : Objects.Value) (w e c : Bool) : Has .t_attributes_data (.attr (.data v w e c))
    | accessor (g s : Option Nat) (e c : Bool) : Has .t_attributes_accessor (.attr (.accessor g s e c))
    | basicExpr : Has .t_expr x → Has .t_ext_expr x
    | basicStat : Has .t_stat x → Has .t_ext_stat x
    | basicProg : Has .t_prog x → Has .t_ext_prog x
    | builtin : Has .t_prealloc x → Has .t_object_loc x
    | astBool (b : Bool) : Has .t_literal (.node "literal_bool" [flag b])
    | astNumber : Has .t_number x → Has .t_literal (.node "literal_number" [x])
    | astNull : Has .t_literal (atom "literal_null")
    | nullary : Has .t_label (atom "label_empty")
    | decl : Has .t_string n → Has (.seq .t_string) ps → Has .t_funcbody b → Has .t_funcdecl (.node "funcdecl_intro" [n,ps,b])
    | unop (s : String) : s ∈ prepost → Has .t_unary_op (atom s)
    | binop (s : String) : s ∈ maths ++ bitFns ++ shifts ++ ["lt","gt","le","ge","and","or"] → Has .t_binary_op (atom ("binary_op_" ++ s))
    | unary (b : Bool) : Has .t_unary (atom (if b then "add_one" else "sub_one"))
    | math (s : String) : s ∈ maths → Has .t_math (atom s)
    | bits (s : String) : s ∈ bitFns ++ shifts → Has .t_bits (atom s)
  inductive Args : List Ty → List T → Prop where
    | nil : Args [] []
    | cons : Has t x → Args ts xs → Args (t :: ts) (x :: xs)
end
abbrev E (t : Ty) := {x : T // Has t x}
''')
 p(end)
with open('JFunctions.lean','w') as f:
 def p(s):print(s,file=f)
 p('import JTypes\n'+ns+'namespace F')
 for i,(fn,k,ts) in enumerate(ops):
  names=['x'+str(j) for j in range(len(ts)-1)]
  bind=''.join(' ('+x+' : E '+t+')' for x,t in zip(names,ts))
  args='['+', '.join(x+'.val' for x in names)+']'
  ev='.nil'
  for x in reversed(names):ev='(.cons '+x+'.property '+ev+')'
  p('def '+fn+params(ts)+bind+' : E '+ts[-1]+' :=\n  ⟨op {} '+quote(k)+' '+args+', .apply (.group'+str(i//32)+' .'+fn+') '+ev+'⟩')
 p('end F')
 for x,y,c in [('expr','ext_expr','basicExpr'),('stat','ext_stat','basicStat'),('prog','ext_prog','basicProg'),('prealloc','object_loc','builtin')]:
  p(f'instance : Coe (E .t_{x}) (E .t_{y}) := ⟨fun a => ⟨a.val, .{c} a.property⟩⟩')
 for k in 'prim_bool prim_string prim_number value_prim value_object resvalue_value resvalue_ref res_normal attributes_data_of attributes_accessor_of full_descriptor_some descriptor_of_attributes env_record_decl JsNumber.of_int label_string stat_expr'.split():
  if (k,1) not in D:continue
  a,b=map(ty,D[k,1])
  p(f'instance : Coe (E {a}) (E {b}) := ⟨F.{links[k,1]}⟩')
 p('''def abnormal (r : Ty) (o : E .t_out) : E (.reply r) :=
  ⟨.node "specret_out" [o.val],.abnormal r o.property⟩
def holds (x : E .t_bool) : Prop := x.val = yes
def parses (cfg : Input) (x : E .t_string) (b : E .t_bool) (p : E .t_prog) : Prop :=
  parseEntry cfg x.val b.val = some (some p.val)

inductive Judgment where
  | javascript (program : E .t_prog) (out : E .t_out)
  | prog (state : E .t_state) (ctx : E .t_execution_ctx) (code : E .t_ext_prog) (out : E .t_out)
  | stat (state : E .t_state) (ctx : E .t_execution_ctx) (code : E .t_ext_stat) (out : E .t_out)
  | expr (state : E .t_state) (ctx : E .t_execution_ctx) (code : E .t_ext_expr) (out : E .t_out)
  | spec {r : Ty} (state : E .t_state) (ctx : E .t_execution_ctx) (code : E (.request r)) (answer : E (.reply r))

def erase : Judgment → Goal T
  | .javascript p o => .javascript p.val o.val
  | .prog s c p o => .prog s.val c.val p.val o.val
  | .stat s c p o => .stat s.val c.val p.val o.val
  | .expr s c p o => .expr s.val c.val p.val o.val
  | .spec s c p o => .spec s.val c.val p.val o.val
''')
 p(end)
from collections import Counter
seen=Counter()
lookup=list(csv.DictReader(open('rules.csv')))
def rewrite(s):
 global rule,bind
 def typ(m):
  t=m[1]
  if t=='Type':return 'Ty'
  if t=='ext_spec':return 'E (.request α)'
  if t=='specret T':return 'E (.reply α)'
  return 'E '+ty(t)
 if rule.startswith('red_spec_call_object_define_props_'):
  s=s.replace('B m "attributes"', 'B m "descriptor"')
  s=s.replace(' attributes"', ' descriptor"').replace(' * attributes)',' * descriptor)')
  s=s.replace('(m.op "descriptor_of_attributes" [v4.val])','v4.val')
  s=s.replace('(m.op "::" [(m.op "++" [v9.val, (m.op "," [v7.val, v3.val])]), (m.op "nil" [])])','(m.op "&" [v9.val, (m.op "," [v7.val, v3.val])])')
 if rule=='red_spec_function_apply_get_args_3':s=s.replace('v4 : B m "object_loc"','v4 : B m "list value"')
 if rule=='red_spec_abort':
  s=s.replace(' (v3 : B m "Type")','').replace('red_spec_abort ','red_spec_abort (α : Ty) ').replace('v3.val, v4.val','(m.op "value" []), v4.val')
 if rule=='red_spec_error_spec':s=s.replace('(v0 : B m "Type")','(α : Ty)')
 s=re.sub(r'B m "([^"]+)"',typ,s.replace('.val',''))
 pat=r'\(m\.op ("(?:[^"\\]|\\.)*") \[([^\[\]]*)\]\)'
 def replace(m):
  k=json.loads(m[1]);args=m[2]
  n=0 if not args else 1+args.count(', ')
  seen[k,n]+=1
  fn=links[k,n]
  if k=='asType':return '(show E .t_'+('value' if 'value_0' in args else 'int')+' from '+args.split(',')[0]+')'
  if k=='@specret_out':return '(abnormal α v4)'
  if k=='@nil':return '(F.nil_0 (a := .t_value))'
  if k=='apply':
   v=args.split(',')[0]
   fn={'(value -> ext_expr)':'alt0','(value -> ext_spec)':'alt1','(int -> int -> int)':'alt2'}.get(bind[v],fn)
  if k=='++' and 'stat_block' not in rule:fn='alt3'
  tail=' '+args.replace(', ',' ') if args else ''
  return '(F.'+fn+tail+')'
 while '(m.op ' in s:
  old=s;s=re.sub(pat,replace,s);assert old!=s,s
 if rule=='red_expr_inequality_op_2':s=s.replace('(choose ', '(choose (α := E .t_prim) ').replace('(choose (α := E .t_prim) (m.holds v9)', '(choose (m.holds v9)')
 if 'F.attributes_accessor_of_descriptor_1' in s:s=s.replace('(choose ((m.holds (F.descriptor_is_generic_', '(choose (α := E .t_attributes) ((m.holds (F.descriptor_is_generic_')
 if rule=='red_spec_env_record_implicit_this_value_1_object':s=s.replace('(choose ', '(choose (α := E .t_value) ')
 if rule=='red_spec_call_global_eval_1_string_not_parse':s=s.replace('(∀ (local0 : E .t_prog), (¬ (m.holds (F.parse_3 v0 v1 local0))))','(parseEntry cfg v0.val v1.val = some none)')
 s=s.replace('m.holds','holds')
 s=re.sub(r'\(holds \(F.parse_3 ([^()]+)\)\)',r'(parses cfg \1)',s)
 return s
out=['import JFunctions',ns]
for i,r in enumerate(lookup):
 rule=r['constructor'];fam=r['family']
 if not i%24:out.append('inductive '+fam+' (cfg : Input) : Judgment → List Judgment → Prop where')
 pos=int(r['lean_line'])-1
 lines=src.splitlines()[pos:pos+int(r['guards'])+2]
 bind=dict(re.findall(r'\((v\d+) : B m "([^"]+)"\)',lines[0]))
 out.append(rewrite('\n'.join(lines)).replace(fam+' m ',fam+' cfg '))
out.append('inductive Applies (cfg : Input) : Judgment → List Judgment → Prop where')
for fam in sorted(set(r['family'] for r in lookup)):out.append('  | use'+fam+' : '+fam+' cfg g xs → Applies cfg g xs')
out.append('''inductive Derives (cfg : Input) : Judgment → Prop where
  | infer : Applies cfg g xs → (∀ x ∈ xs, Derives cfg x) → Derives cfg g
''')
resolved='\n'.join(out)+end
Path('JTyped.lean').write_text(resolved)
code=resolved.splitlines()
byname={m[1]:i for i,line in enumerate(code) if (m:=re.match(r"  \| (red_[\w']+) ",line))}
assert len(byname)==938
intro=['import JTyped',ns,'''variable {cfg : Input} {g x y : Judgment}
theorem leaf (r : Applies cfg g []) : Derives cfg g :=
  .infer r (by simp)
theorem one (r : Applies cfg g [x]) (a : Derives cfg x) : Derives cfg g :=
  .infer r (by simpa using a)
theorem two (r : Applies cfg g [x,y]) (a : Derives cfg x) (b : Derives cfg y) : Derives cfg g :=
  .infer r (by simpa using And.intro a b)
namespace Derives''']
# Retain the resolved expressions before the introduction theorems regroup
# premises. calls.py joins this temporary snapshot with the totality proofs.
from calls import observation
resolved_sites=[]
audit=['import JTIntro']
with open('typed-rules.csv','w') as fp:
 w=csv.writer(fp);w.writerow(['coq_line','constructor','lean_line','intro_line','judgement','guards','children','binders'])
 for r in lookup:
  k=r['constructor'];i=byname[k];j=i+1;fam=r['family']
  vs=code[i].split(' '+k+' ')[1].removesuffix(' :')
  args=re.findall(r'\((v\d+|α) : ',vs)
  gs=[]
  while code[j].endswith(' →'):gs.append(code[j].strip()[:-2]);j+=1
  c,xs=code[j].strip().split(fam+' cfg ')[1].split(') [',1)
  c+=')';xs=[] if xs==']' else re.split(r', (?=\(\.(?:javascript|stat|prog|spec|expr) )',xs[:-1])
  assert len(gs)==int(r['guards']) and len(xs)+len(gs)==int(r['premises'])
  resolved_sites.append(observation(k,vs,gs,c,xs))
  hs=['(h'+str(a)+' : '+e+')' for a,e in enumerate(gs)]
  args+=['h'+str(a) for a in range(len(gs))]
  ds=['(d'+str(a)+' : Derives cfg '+e+')' for a,e in enumerate(xs)]
  w.writerow([r['coq_line'],k,i+1,sum(x.count('\n')+1 for x in intro)+1,r['judgement'],len(gs),len(xs),vs])
  intro.append('theorem '+k+' '+vs+'\n    '+' '.join(hs+ds)+' :\n    Derives cfg '+c+' :=\n  '+['leaf','one','two'][len(xs)]+' (Applies.use'+fam+' ('+fam+'.'+k+' '+' '.join(args)+'))'+['',' d0',' d0 d1'][len(xs)])
  audit.append('#print axioms JsProof.JSCert.Typed.Derives.'+k)
Path('JTIntro.lean').write_text('\n'.join(intro)+'\nend Derives\n'+end)
Path('JTAudit.lean').write_text('\n'.join(audit)+'\n')
with open('typed-ops.csv','w') as f:
 w=csv.writer(f);w.writerow(['symbol','arity','function','arguments','result'])
 for fn,k,ts in ops:w.writerow([k,len(ts)-1,fn,';'.join(ts[:-1]),ts[-1]])
 for k,n in rows:
  if k in ['asType','int','value','@nil','@specret_out']:w.writerow([k,n,'elaborated', '',{'asType':'show','int':'Ty.t_int','value':'Ty.t_value','@nil':'seq value','@specret_out':'reply α'}[k]])
Path('typed-sites.json').write_text(json.dumps(resolved_sites,ensure_ascii=False)+'\n')
