import JData
namespace JsProof.JSCert.Concrete
open Objects
set_option maxHeartbeats 7000000
def globalEnv := T.z 0
def rootLex := ls [globalEnv]
def ctx (l v t s : T) := T.node "ctx" [l,v,t,s]
def newObject (proto name : T) : T :=
  let p := match proto with
    | .val (.object i) => some i
    | _ => none
  .node "object" [.obj {prototype := p},name, nilV]

def slot (o : T) (key : String) : T :=
  match o.atN 0 with
  | .obj a =>
    match key with
    | "object_proto_" => (a.prototype.map loc).getD nullV
    | "object_extensible_" => flag a.extensible
    | "object_class_" => o.atN 1
    | _ =>
      let d := if ["get","get_own_prop","get_prop","put","can_put","has_prop","delete","default_value","define_own_prop"].any
        (fun n => key == "object_" ++ n ++ "_") then atom ("builtin_" ++ (key.drop 7).toString ++ "default") else absent
      getKey (o.atN 2) (atom key) d
  | _ => .fault "missing object"
def setSlot (o : T) (k : String) (v : T) :=
  let m := removeKey (o.atN 2) (atom k)
  let clean := o.replaceAt 2 m
  if slot clean k == v then clean else
    clean.replaceAt 2 (ls ((pair (atom k) v :: m.args).mergeSort fun a b => decide ((a.atN 0).tag ≤ (b.atN 0).tag)))
def setSlots (o : T) (kvs : List (String × T)) := kvs.foldl (fun a p => setSlot a p.1 p.2) o
def modify (o : T) (f : Object → Object) :=
  match o.atN 0 with
  | .obj a => o.replaceAt 0 (.obj (f a))
  | _ => .fault "modify"
def getObj (s l : T) := getKey (s.atN 0) l (.fault "dangling")
def store (s l o : T) := s.replaceAt 0 (putKey (s.atN 0) l o)
def envWrite (s l e : T) := s.replaceAt 1 (putKey (s.atN 1) l e)
def allocEnv (s lex e : T) :=
  match s.atN 2 with
  | .z i => pair (ls (.z i :: lex.args)) (envWrite (s.replaceAt 2 (.z (i+1))) (.z i) e)
  | _ => .fault "env"
def envDecl (ed : T) := T.node "env_record_decl" [ed]
def envObj (o b : T) := T.node "env_record_object" [o,b]
def ownKeys (s l xs : T) (enumerable : Bool) : T :=
  match (getObj s l).atN 0 with
  | .obj a =>
    let keys := a.properties.filterMap fun (k,d) =>
      match k with
      | .string u => if !enumerable || d.enumerable then some (units u) else none
      | _ => none
    flag (xs.args.length == keys.length && keys.all xs.args.contains)
  | _ => no
def callSlot (s v : T) := if v.ty == "object" then slot (getObj s v) "object_call_" else absent
def objTest (s l : T) (k : String) (v : T) := flag (slot (getObj s l) k == v)
/-- JsCommon.v, spec_function_get_error_case first requires an object.
A primitive or missing location provides no function body. In particular
we never project a slot from a "dangling" lookup or a non-object. -/
def callerCode (s v : T) : T :=
  match v with
  | .val (.object _) =>
    match getKey (s.atN 0) v with
    | .node "object" [.obj _,_,m] => getKey m (atom "object_code_")
    | _ => absent
  | _ => absent

/-- Some body → its program → the program's strict flag. A missing
component means no match, without generating a failed index read. -/
def callerStrict (code : T) : Bool :=
  code.tag == "Some" &&
    (((code.args[0]?.bind fun body => body.args[0]?).bind fun prog => prog.args[0]?) == some yes)

def heapOps : String → List T → Option T
  | "object_new", [p,c] => some (newObject p c)
  | "object_binds", [s,l,o] => some (flag (getObj s l == o))
  | "object_write", [s,l,o] => some (store s l o)
  | "object_alloc", [s,o] => do
    let .z i := s.atN 2 | none
    let l := loc (i.toNat + 65536)
    return pair l (store (s.replaceAt 2 (.z (i+1))) l o)
  | "object_proto_", [o] => some (slot o "object_proto_")
  | "object_class_", [o] => some (slot o "object_class_")
  | "object_extensible_", [o] => some (slot o "object_extensible_")
  | "object_get_own_prop_", [o] => some (slot o "object_get_own_prop_")
  | "object_prim_value_", [o] => some (slot o "object_prim_value_")
  | "object_proto", [s,l,v] => some (objTest s l "object_proto_" v)
  | "object_class", [s,l,v] => some (objTest s l "object_class_" v)
  | "object_extensible", [s,l,v] => some (objTest s l "object_extensible_" v)
  | "object_prim_value", [s,l,v] => some (objTest s l "object_prim_value_" (present v))
  | "object_method", [m,s,l,v] => some (objTest s l m.tag v)
  | "object_property", [s,l,.val (.primitive (.text k)),a] =>
    match (getObj s l).atN 0 with
    | .obj o => some (flag (opt T.attr (o.own (.string k)) == a))
    | _ => some no
  | "object_set_property", [s,l,.val (.primitive (.text k)),.attr a,r] =>
    let o := modify (getObj s l) (fun o => o.put (.string k) a)
    some (flag (o.ok && store s l o == r))
  | "object_rem_property", [s,l,.val (.primitive (.text k)),r] =>
    let o := modify (getObj s l) (fun o => o.erase (.string k))
    some (flag (o.ok && store s l o == r))
  | "object_properties_keys_as_list", [s,l,xs] => some (ownKeys s l xs false)
  | "object_properties_enumerable_keys_as_list", [s,l,xs] => some (ownKeys s l xs true)
  | "object_heap_set_extensible", [b,s,l,r] =>
    let o := modify (getObj s l) (fun a => {a with extensible := b == yes})
    some (flag (o.ok && store s l o == r))
  | "object_set_class", [o,c] => some (o.replaceAt 1 c)
  | "object_set_proto", [o,p] =>
    some (modify o fun a => {a with prototype := if p == nullV then none else p.acc?.join})
  | "object_set_extensible", [o,b] | "object_with_extension", [o,b] =>
    some (modify o fun a => {a with extensible := b == yes})
  | "object_with_primitive_value", [o,v] => some (setSlot o "object_prim_value_" (present v))
  | "object_with_get", [o,v] => some (setSlot o "object_get_" v)
  | "object_with_get_own_property", [o,v] => some (setSlot o "object_get_own_prop_" v)
  | "object_for_array", [o,v] => some (setSlot o "object_define_own_prop_" v)
  | "object_for_args_object", [o,m,g,h,d,r] => some (setSlots o [
      ("object_parameter_map_",present m),("object_get_",g),("object_get_own_prop_",h),
      ("object_define_own_prop_",d),("object_delete_",r)])
  | "object_with_invokation", [o,c,f,h] => some (setSlots o [
      ("object_construct_",c),("object_call_",f),("object_has_instance_",h)])
  | "object_with_details", [o,s,p,c,t,b,a,m] => some (setSlots o [
      ("object_scope_",s),("object_formal_parameters_",p),("object_code_",c),
      ("object_target_function_",t),("object_bound_this_",b),("object_bound_args_",a),("object_parameter_map_",m)])
  | "callable", [s,v,b] => some (flag (callSlot s v == b))
  | "is_callable", [s,v] => some (flag ((callSlot s v).tag == "Some"))
  | "value_viewable_as", [c,s,v,w] => some (flag (if v.ty != "object" then v == w else
      slot (getObj s v) "object_class_" == c && slot (getObj s v) "object_prim_value_" == present w))
  | "typeof_value", [s,v] => some (text (match v.ty with
    | "object" => if (callSlot s v).tag == "Some" then "function" else "object"
    | "undef" => "undefined"
    | "null" => "object"
    | "bool" => "boolean"
    | t => t))
  | "spec_function_get_error_case", [s,x,v] =>
    some (flag (x == text "caller" && callerStrict (callerCode s v)))
  | _,_ => none

def refs : String → List T → Option T
  | "env_loc_global_env_record", [] => some globalEnv
  | "env_record_binds", [s,l,e] => some (flag (getKey (s.atN 1) l == e))
  | "env_record_write", [s,l,e] => some (envWrite s l e)
  | "env_record_write_decl_env", [s,l,x,m,v] =>
    let e := getKey (s.atN 1) l
    some (if e.tag == "env_record_decl" then envWrite s l (envDecl (putKey (e.atN 0) x (pair m v))) else s)
  | "decl_env_record_binds", [d,x,m,v] => some (flag (getKey d x == pair m v))
  | "decl_env_record_indom", [d,x] => some (flag (getKey d x != absent))
  | "decl_env_record_rem", [d,x] => some (removeKey d x)
  | "lexical_env_alloc_decl", [s,l] => some (allocEnv s l (envDecl nilV))
  | "lexical_env_alloc_object", [s,l,o,b] => some (allocEnv s l (envObj o b))
  | "mutability_of_bool", [b] => some (atom (if b == yes then "mutability_deletable" else "mutability_nondeletable"))
  | "mutability_is_mutable", [m] => some (flag (m.tag != "mutability_immutable"))
  | "execution_ctx_intro_same", [l,t,s] => some (ctx l l t s)
  | "execution_ctx_lexical_env", [c] => some (c.atN 0)
  | "execution_ctx_variable_env", [c] => some (c.atN 1)
  | "execution_ctx_this_binding", [c] => some (c.atN 2)
  | "execution_ctx_strict", [c] => some (c.atN 3)
  | "execution_ctx_with_lex", [c,l] => some (c.replaceAt 0 l)
  | "execution_ctx_with_lex_same", [c,l] => some ((c.replaceAt 0 l).replaceAt 1 l)
  | "spec_identifier_resolution", [c,x] => some (.node "spec_lexical_env_get_identifier_ref" [c.atN 0,x,c.atN 3])
  | "ref_create_env_loc", [l,x,b] => some (.node "ref" [.node "ref_base_type_env_loc" [l],x,b])
  | "ref_create_value", [v,x,b] => some (.node "ref" [.node "ref_base_type_value" [v],x,b])
  | "ref_base", [r] => some (r.atN 0)
  | "ref_name", [r] => some (r.atN 1)
  | "ref_strict", [r] => some (r.atN 2)
  | "ref_is_env_record", [r,l] => some (flag (r.atN 0 == .node "ref_base_type_env_loc" [l]))
  | "ref_is_value", [r,v] => some (flag (r.atN 0 == .node "ref_base_type_value" [v]))
  | "ref_is_property", [r] => some (flag ((r.atN 0).tag == "ref_base_type_value" && (r.atN 0).atN 0 != undef))
  | "ref_is_unresolvable", [r] => some (flag (r.atN 0 == .node "ref_base_type_value" [undef]))
  | "ref_has_primitive_base", [r] => some (flag (["bool","number","string"].contains ((r.atN 0).atN 0).ty))
  | _,_ => none
end JsProof.JSCert.Concrete
