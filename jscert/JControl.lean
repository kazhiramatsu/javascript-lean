import JOut
import JNumbers
namespace JsProof.JSCert.Concrete
open Values
set_option maxHeartbeats 6000000

def asVal : T → T
  | .z i => num (.ofInt i)
  | t => t
def emptyRV := atom "resvalue_empty"
def emptyLab := atom "label_empty"
def result (kind : String) (v := emptyRV) (l := emptyLab) :=
  T.node "res" [atom ("restype_" ++ kind),asVal v,l]
def normal (x : T) := if x.tag == "res" then x else result "normal" x
def outAt (x : T) : T :=
  match outPositions.find? (fun p => p.1 == x.tag) with
  | none => absent
  | some (_,i,spec) =>
    let y := x.atN i
    if !spec then present y else if y.tag == "specret_out" then present (y.atN 0) else absent

/-- JsPrettyInterm.v:1621–1669. Divergence and the absence of an
outcome carry no completion record. Inspect fields only if it exists. -/
def catchFields (o : T) : String × T :=
  match o.args[1]? with
  | some r => ((r.atN 0).tag,r.atN 2)
  | none => ("",absent)

def catchesResult (x : T) (term : Bool) (rt : String) (lab : T) : Bool :=
  let br := rt == "restype_break"
  match x.tag with
  | "stat_for_6" | "stat_for_7" => true
  | "stat_block_2" | "prog_2" | "stat_try_3" => term
  | "stat_label_1" => br && x.atN 0 == lab
  | "stat_do_while_2" | "stat_while_3" => (br || rt == "restype_continue") && (x.atN 0).args.contains lab
  | "stat_try_1" => rt == "restype_throw" && (x.atN 1).tag == "Some"
  | "stat_switch_2" => br && (x.atN 1).args.contains lab
  | "stat_switch_nodefault_6" | "stat_switch_default_8" | "stat_switch_default_A_5" =>
    term && rt != "restype_normal" && rt != "restype_throw"
  | "spec_call_default_3" => rt == "restype_return"
  | "spec_call_global_eval_3" => rt == "restype_throw"
  | _ => false

def caught (x : T) : Bool :=
  let o := (outAt x).orElseV absent
  let fields := catchFields o
  catchesResult x (o.tag == "out_ter") fields.1 fields.2

def control : String → List T → Option T
  | "res_intro", [k,v,l] => some (.node "res" [k,asVal v,l])
  | "res_break", [l] => some (result "break" emptyRV l)
  | "res_continue", [l] => some (result "continue" emptyRV l)
  | "res_empty", [] => some (result "normal")
  | "res_normal", [v] => some (result "normal" v)
  | "res_return", [v] => some (result "return" v)
  | "res_throw", [v] => some (result "throw" v)
  | "res_value", [r] => some (r.atN 1)
  | "res_type", [r] => some (r.atN 0)
  | "res_label_in", [r,l] => some (flag (l.args.contains (r.atN 2)))
  | "res_overwrite_value_if_empty", [v,r] => some (if r.atN 1 == emptyRV then r.replaceAt 1 v else r)
  | "resvalue_is_ref", [x] => some (flag (x.tag == "ref"))
  | "abrupt_res", [r] => some (flag (r.atN 0 != atom "restype_normal"))
  | "abort", [o] => some (flag (o.tag == "out_div" || (o.tag == "out_ter" && (o.atN 1).atN 0 != atom "restype_normal")))
  | "abort_intercepted_expr", [x] | "abort_intercepted_prog", [x]
  | "abort_intercepted_stat", [x] => some (flag (caught x))
  | "abort_intercepted_spec", [_] | "implementation_prealloc", [_] => some no
  | "out_of_ext_expr", [x] | "out_of_ext_stat", [x]
  | "out_of_ext_spec", [x] | "out_of_ext_prog", [x] => some (outAt x)
  | "out_void", [s] => some (.node "out_ter" [s,result "normal"])
  | "out_ter", [s,r] => some (.node "out_ter" [s,normal r])
  | "@specret_out", [_,o] => some (.node "specret_out" [o])
  | "ret", [s,x] | "specret_val", [s,x] | "dret", [s,x] => some (.node "specret_val" [s,x])
  | "vret", [s,x] => some (.node "specret_val" [s,asVal x])
  | "resvalue_value", [v] | "resvalue_ref", [v] | "value_object", [v] | "value_prim", [v]
  | "prim_bool", [v] | "prim_number", [v] | "prim_string", [v] => some (asVal v)
  | "prim_null", [] | "null", [] => some nullV
  | "prim_undef", [] | "undef", [] => some undef
  | "true", [] | "strictness_true", [] | "throw_true", [] | "provide_this_true", [] => some yes
  | "false", [] | "strictness_false", [] | "throw_false", [] | "throw_irrelevant", [] => some no
  | "neg", [b] | "negb", [b] => some (flag (b == no))
  | "&&", [a,b] => some (flag (a == yes && b == yes))
  | "||", [a,b] => some (flag (a == yes || b == yes))
  | "%Z", [x] | "%string", [x] => some x
  | "asType", [x,t] => some (if t.tag == "value" then asVal x else x)
  | "nil", [] | "@nil", [_] => some nilV
  | "::", [x,xs] => some (ls (x :: xs.args))
  | "&", [xs,x] => some (ls (xs.args ++ [x]))
  | "++", [.node "list" a,.node "list" b] | "LibList.append", [.node "list" a,.node "list" b] => some (ls (a++b))
  | "length", [xs] => some (.z xs.args.length)
  | "ZNth", [.z i,xs,x] => some (flag (i ≥ 0 && xs.args[i.toNat]? == some x))
  | "Mem", [x,xs] => some (flag (xs.args.contains x))
  | "Forall", [.node "eqSection" [x],xs] => some (flag (xs.args.all (· == x)))
  | "unsome_default", [d,x] => some (x.orElseV d)
  | "arguments_first_and_rest", [xs,p] => some (flag (p == pair (xs.args.headD undef) (ls xs.args.tail)))
  | "arguments_from", [xs,ys] => some (flag (ys.args.zipIdx.all fun (x,i) => x == xs.args[i]?.getD undef))
  | _,_ => none

def unaryFns := ["spec_to_boolean","spec_to_int32","spec_to_number","spec_to_object","spec_to_uint32","spec_to_primitive_auto"]
def prepost := ["unary_op_pre_incr","unary_op_pre_decr","unary_op_post_incr","unary_op_post_decr"]
def maths := ["mult","div","mod","sub"]
def shifts := ["left_shift","right_shift","unsigned_right_shift"]
def bitFns := ["bitwise_and","bitwise_or","bitwise_xor"]
def opMatches (x f : T) (ks : List String) := ks.contains f.tag && x.tag == "binary_op_" ++ f.tag
def operators : String → List T → Option T
  | "spec_to_primitive_auto", [x] => some (.node "spec_to_primitive" [x,absent])
  | "prepost_op", [x,f,b] => some (flag (prepost.contains x.tag &&
      f.tag == (if x.tag.endsWith "incr" then "add_one" else "sub_one") && b == flag (x.tag.startsWith "unary_op_pre")))
  | "prepost_unary_op", [x] => some (flag (prepost.contains x.tag))
  | "regular_unary_op", [x] => some (flag (!(prepost ++ ["unary_op_delete","unary_op_typeof"]).contains x.tag))
  | "regular_binary_op", [x] => some (flag (!["binary_op_and","binary_op_or"].contains x.tag))
  | "puremath_op", [x,f] => some (flag (opMatches x f maths))
  | "shift_op", [x,b,f] => some (flag (opMatches x f shifts && b == flag (f.tag == "unsigned_right_shift")))
  | "bitwise_op", [x,f] => some (flag (opMatches x f bitFns))
  | "inequality_op", [x,r,n] => some (flag (["binary_op_lt","binary_op_gt","binary_op_le","binary_op_ge"].contains x.tag &&
      r == flag (["binary_op_gt","binary_op_le"].contains x.tag) && n == flag (["binary_op_le","binary_op_ge"].contains x.tag)))
  | "lazy_op", [x,b] => some (flag ((x.tag == "binary_op_or" && b == yes) || (x.tag == "binary_op_and" && b == no)))
  | "apply", [f,.z a,.z b] => some (bitsOp f.tag a b)
  | "apply", [f,.val (.primitive (.number a)),.val (.primitive (.number b))] => some (math f.tag a b)
  | "apply", [f,x] => do
    if f.tag == "spec_to_primitive_auto" then return .node "spec_to_primitive" [x,absent]
    if unaryFns.contains f.tag then return .node f.tag [x]
    let .val (.primitive (.number n)) := x | none
    guard (["add_one","sub_one"].contains f.tag)
    return math (if f.tag == "add_one" then "JsNumber.add" else "sub") n (.ofNat 1)
  | "method_of_preftype", [p] => some (text (if p.tag == "preftype_number" then "valueOf" else "toString"))
  | "other_preftypes", [p] => some (atom (if p.tag == "preftype_number" then "preftype_string" else "preftype_number"))
  | _,_ => none
end JsProof.JSCert.Concrete
