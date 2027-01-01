import JConcrete
import JIntro
namespace JsProof.JSCert.Concrete
open Objects Values
set_option maxHeartbeats 5000000
def sample := op {}
def fixture (k : String) (n : Nat) : List T := Id.run do
  let i := T.z 1
  let z := num (.ofNat 1)
  let s := text "a"
  let l := pre "prealloc_global"
  let o := getObj initial l
  let d := T.attr (.fresh .undef)
  let a := T.attr (.accessor none none false false)
  let f := T.fields {}
  let p := program no []
  let b := T.node "funcbody_intro" [p,s]
  let c := ctx rootLex rootLex l no
  let r := T.node "ref" [.node "ref_base_type_value" [l],s,no]
  if n == 0 then return []
  if k.startsWith "object_with_" || k.startsWith "object_for_" then return o :: List.replicate (n-1) absent
  if k.startsWith "object_" && n == 1 then return [o]
  if k.startsWith "descriptor_with_" then return [f,absent]
  if k.startsWith "descriptor_" && n == 1 then return [if k == "descriptor_of_attributes" then d else f]
  if k.startsWith "attributes_" && n == 1 then
    if k.endsWith "_of_descriptor" then return [f]
    if k.endsWith "_of_attributes_data" then return [d]
    if k.startsWith "attributes_accessor" || k.endsWith "_of_attributes_accessor" then return [a]
    if k.startsWith "attributes_data_intro" then return [undef]
    return [d]
  if k.startsWith "ref_" && n == 1 then return [r]
  if k.startsWith "funcdecl_" then return [.node "funcdecl_intro" [s,nilV,b]]
  if k.startsWith "funcbody_" then return [b]
  if k.startsWith "prog_" then return [p]
  if k.startsWith "execution_ctx_" && n == 1 && k != "execution_ctx_initial" then return [c]
  match k with
  | "+" | "-" | "<" | ">" | "<=" | ">=" => return [i,i]
  | "abs" | "JsNumber.modulo_32" | "JsNumber.int32_bitwise_not" | "JsNumber.of_int" => return [i]
  | "JsNumber.to_uint32" | "JsNumber.to_int32" | "JsNumber.to_string" | "JsNumber.neg"
  | "convert_number_to_integer" => return [z]
  | "String.length" => return [s]
  | "string_concat" | "String.append" => return [s,s]
  | "string_sub" => return [s,i,i]
  | "++" | "LibList.append" => return [nilV,nilV]
  | "ZNth" => return [i,nilV,s]
  | "Forall" => return [.node "eqSection" [absent],nilV]
  | "apply" => return if n == 2 then [atom "add_one",z] else [atom "sub",z,z]
  | "add_infos_prog" => return [no,p]
  | "convert_literal_to_prim" => return [atom "literal_null"]
  | "string_of_propname" => return [.node "propname_string" [s]]
  | "attributes_change_accessor_on_non_configurable" => return [a,f]
  | "attributes_data_with_value" | "attributes_data_with_writable" | "attributes_with_configurable" => return [d,yes]
  | "attributes_update" | "attributes_change_data_on_non_configurable"
  | "attributes_change_enumerable_on_non_configurable" => return [d,f]
  | "attributes_accessor_intro" => return [undef,undef,no,no]
  | "descriptor_intro" => return List.replicate 6 absent
  | "descriptor_contains" => return [f,f]
  | "env_record_write" => return [initial,globalEnv,envDecl nilV]
  | "env_record_write_decl_env" => return [initial,globalEnv,s,atom "mutability_deletable",z]
  | "lexical_env_alloc_decl" => return [initial,rootLex]
  | "lexical_env_alloc_object" => return [initial,rootLex,l,no]
  | "execution_ctx_with_lex" | "execution_ctx_with_lex_same" => return [c,rootLex]
  | "spec_identifier_resolution" => return [c,s]
  | "object_alloc" => return [initial,o]
  | "object_write" => return [initial,l,o]
  | "object_set_class" => return [o,s]
  | "object_set_proto" => return [o,nullV]
  | "object_set_extensible" => return [o,no]
  | "object_property" => return [initial,l,s,absent]
  | "object_rem_property" => return [initial,l,s,initial]
  | "object_set_property" => return [initial,l,s,d,initial]
  | "prealloc_native_error" | "prealloc_native_error_proto" => return [atom "native_error_type"]
  | "res_value" | "res_type" => return [result "normal"]
  | "unsome_default" => return [undef,absent]
  | _ => return List.replicate n yes

def checkCase (label : String) (b : Bool) : IO Unit := do
  unless b do throw (IO.userError label)

def regress : IO Unit := do
  let mut failures := []
  for (k,n,route) in catalog do
    let args := if route == "compute" then fixture k n else List.replicate n yes
    unless args.length == n && (sample k args).ok do failures := (k,n)::failures
  unless failures.isEmpty do throw (IO.userError (reprStr failures))
  IO.println s!"dispatch {catalog.length}"
  let z := num (.ofNat 1)
  let s := initial
  let l := pre "prealloc_global"
  let a := T.attr (.fresh .undef)
  let o := getObj s l
  let f := sample "descriptor_intro" [absent,absent,present undef,absent,absent,absent]
  let updated := store s l (modify o fun x => x.put (.string [97]) (.fresh .undef))
  let t := text "a"
  let r := result "throw" yes
  let out := T.node "out_ter" [s,r]
  let st := T.node "stat_try_1" [out,present (pair t (atom "stat_debugger")),absent]
  let eval := T.node "spec_call_global_eval_1" [yes,t]
  let cases : List (String × Bool) := [
    ("closed", !(sample "unknown" []).ok && !(sample "true" [yes]).ok),
    ("fault", !(sample "Some" [.fault "bad"]).ok),
    ("initial", s.ok && initialObjects.length == 74 && preNames.all (fun k => (getObj s (pre k)).ok)),
    ("call", sample "is_callable" [s,pre "prealloc_global_eval"] == yes),
    ("proto", sample "object_proto_" [o] == pre "prealloc_object_proto"),
    ("method", sample "object_method" [atom "object_get_",s,l,atom "builtin_get_default"] == yes),
    ("attribute", sample "object_property" [updated,l,t,present a] == yes),
    ("write", sample "object_set_property" [s,l,t,a,updated] == yes),
    ("absent", sample "object_property" [s,l,t,absent] == yes),
    ("accessor", sample "descriptor_is_accessor" [f] == yes && f != T.fields {}),
    ("nonconfig", sample "attributes_change_data_on_non_configurable"
      [.attr (.data .undef false false false),.fields {value := some (.primitive .null)}] == yes),
    ("negzero", sample "strict_equality_test" [num .posZero,num .negZero] == yes && num .posZero != num .negZero),
    ("nan", sample "strict_equality_test" [num .nan,num .nan] == no),
    ("int32", sample "JsNumber.to_int32" [num (.ofNat 4294967295)] == .z (-1)),
    ("uint32", sample "JsNumber.to_uint32" [num (.ofInt (-1))] == .z 4294967295),
    ("decimal", sample "convert_prim_to_number" [text " 1.25 "] == num (.ofBits 0x3ff4000000000000)),
    ("format", numberString (.ofBits 0x3fb999999999999a) == "0.1"),
    ("utf16", sample "String.length" [text "😀"] == .z 2),
    ("math", sample "apply" [atom "JsNumber.add",z,z] == num (.ofNat 2)),
    ("bits", sample "apply" [atom "right_shift",.z (-3),.z 1] == .z (-2)),
    ("mod", sample "apply" [atom "mod",num (.ofInt (-5)),num (.ofNat 2)] == num (.ofInt (-1))),
    ("throw", sample "abort" [out] == yes && sample "abort_intercepted_stat" [st] == yes),
    ("position", sample "out_of_ext_stat" [st] == present out),
    ("parse", sample "parse" [text "1",no,oneExpr no (.node "expr_literal" [.node "literal_number" [z]])] == yes),
    ("missing", !allowed {} (.expr s no eval out)),
    ("negative", allowed {parses := [(t,yes,none),(t,no,none)]} (.expr s no eval out)),
    ("sort", sortOK "state" s && !sortOK "state" z && !sortOK "missing" yes),
    ("coercion", sample "out_ter" [s,z] == sample "out_ter" [s,result "normal" z])]
  for (k,b) in cases do checkCase k b
  IO.println s!"expected {cases.length}"

#eval regress

theorem literalStep (cfg : Input) (s : B (model cfg) "state") (c : B (model cfg) "execution_ctx")
    (l : B (model cfg) "literal") (v : B (model cfg) "value")
    (h : v.val = op cfg "convert_literal_to_prim" [l.val]) :
    Derives (model cfg) (.expr s.val c.val (op cfg "expr_literal" [l.val]) (op cfg "out_ter" [s.val,v.val])) :=
  Derives.red_expr_literal s c l v h
#print axioms literalStep
#print axioms Checked.erase

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem literalTrue (s : B (model {}) "state") (c : B (model {}) "execution_ctx") :
    Derives (model {}) (.expr s.val c.val (op {} "expr_literal" [.node "literal_bool" [yes]])
      (op {} "out_ter" [s.val,yes])) := by
  let l : B (model {}) "literal" := ⟨T.node "literal_bool" [yes], by
    change sortOK "literal" (.node "literal_bool" [yes]) = true
    simp only [sortOK, T.ok, yes, flag, List.all_cons, List.all_nil, Bool.and_true]
    <;> decide +kernel⟩
  let v : B (model {}) "value" := ⟨yes,by change sortOK "value" yes = true; simp [sortOK, yes,flag,T.ok,T.ty]⟩
  exact literalStep {} s c l v (by
    change yes = op {} "convert_literal_to_prim" [.node "literal_bool" [yes]]
    simp only [op, T.ok, yes, flag, List.all_cons, List.all_nil, Bool.and_true]
    <;> rfl)
#print axioms literalTrue
end JsProof.JSCert.Concrete
