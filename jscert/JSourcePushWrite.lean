import JSourcePushCast

/-! An empty argument list suppresses element writes but still
    requires one strict write to length. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 4000000
set_option maxRecDepth 17000
set_option Elab.async false

set_option autoImplicit false

namespace JsProof.JSCert.Source
open Concrete Typed Values
open Objects hiding readDescriptor
open Typed.Total Typed.Total.Heap Typed.Invariant Typed.Invariant.Window
open Typed.Invariant.Script.Global Typed.Invariant.Script.GetSteps
open Typed.Invariant.Control Typed.Routing
open Restore (readDescriptor)

attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Input} {st post : E .t_state} {cx : E .t_execution_ctx}
  {out : E .t_out} {i : Nat} {word : Text} {strict dot : Bool}
  {key : E .t_string} {e : E .t_expr} {l : E .t_object_loc}
  {desc : Descriptor} {x : E .t_value} {v : Objects.Value}

open Typed.Invariant.Script.PushSteps
variable {n j : Nat} {addr : E .t_object_loc} {expr : E .t_ext_expr}
  {integer : E .t_int} {number : E .t_number} {ans : E (.reply .t_int)}
  {req : E (.request .t_int)} {o : Object} {c m : T}

theorem Push.empty (ptr : l.val.ok = true) (clean : integer.val.ok = true) :
    Execution.Derives cfg (.expr st cx (F.spec_call_array_proto_push_4_3 l F.nil_0 integer) out) ↔
    Execution.Derives cfg (.expr st cx
      (F.spec_call_array_proto_push_5_2 l (F.JsNumber_of_int_1 integer)) out) := by
  refine ⟨?_,.red_spec_call_array_proto_push_4_empty _ _ _ _ _⟩
  intro run
  have code : (F.spec_call_array_proto_push_4_3 l F.nil_0 integer).val =
      .node "spec_call_array_proto_push_4" [l.val,nilV,integer.val] := by
    change op {} _ [l.val,(@F.nil_0 .t_value).val,integer.val] = _
    rw [Accessor.empty_args]
    exact node_eq r580 (by simp [ptr,nilV,atom,T.ok,clean])
  generalize F.spec_call_array_proto_push_4_3 l F.nil_0 integer = term at code run
  cases at_spec_call_array_proto_push_4 run code (Script.Global.quiet rfl) with
  | red_spec_call_array_proto_push_4_empty _ _ base val _ next =>
    obtain ⟨addr,_,item⟩ := triple (unwrap r580 code).2
    rw [show base = l from Subtype.ext addr,show val = integer from Subtype.ext item] at next
    exact next
  | red_spec_call_array_proto_push_4_nonempty _ _ _ first rest =>
    have args : op {} "::" [first.val,rest.val] = nilV := (triple (unwrap r580 code).2).2.1
    rw [compute_eq (v:=ls (first.val :: rest.val.args)) r47 (node_inputs args) rfl] at args
    nomatch (T.node.inj args).2

theorem Push.write (ptr : l.val.ok = true) (value : x.val.ok = true) :
    Execution.Derives cfg (.expr st cx (F.spec_call_array_proto_push_5_2 l x) out) ↔
    ∃ ret, Execution.Derives cfg (.expr st cx
      (F.spec_object_put_4 l F.lit27 x F.throw_true_0) ret) ∧
      Execution.Derives cfg (.expr st cx (F.spec_call_array_proto_push_6_2 x ret) out) := by
  refine ⟨?_,fun ⟨_,put,next⟩ => .red_spec_call_array_proto_push_5 _ _ _ _ _ _ put next⟩
  intro run
  have code : (F.spec_call_array_proto_push_5_2 l x).val =
      .node "spec_call_array_proto_push_5" [l.val,x.val] := node_eq r584 (both_ok ptr value)
  generalize F.spec_call_array_proto_push_5_2 l x = term at code run
  cases at_spec_call_array_proto_push_5 run code (Script.Global.quiet rfl) with
  | red_spec_call_array_proto_push_5 _ _ base val _ result put next =>
    obtain ⟨addr,item⟩ := pair_args (unwrap r584 code).2
    rw [show val = x from Subtype.ext item] at put next
    rw [show base = l from Subtype.ext addr] at put
    exact ⟨_,put,next⟩

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Push.empty
#print axioms JsProof.JSCert.Source.Push.write
