import JSourceSetterDispatch
import JSourceReceiverExit

/-! Put propagates an abrupt completion or divergence unchanged. A
    direct normal return and the generic abort rule cannot both apply. -/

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

variable {raised reply : E .t_out} {expr : E .t_ext_expr}
  {item : E .t_value} {returned : Objects.Value} {b : E .t_bool}
  {g : Option Nat} {en co : Bool} {n : Nat}

theorem Setter.no_return {s r : T} (h : Receiver.Jump raised)
    (eq : op {} "out_ter" [s,op {} "res_normal" [r]] = raised.val) : False := by
  rcases h with div | ⟨t,result,same,_,_,bad⟩
  · rw [div] at eq
    rw [compute_eq (v := done s (Concrete.normal (op {} "res_normal" [r])))
      r379 (node_inputs eq) rfl] at eq
    exact (by decide : ("out_ter" : String) ≠ "out_div") (T.node.inj eq).1
  have normal := (normal_stored (eq.trans same)).2
  rw [normal] at bad
  exact bad rfl

theorem Setter.propagate (h : Receiver.Jump raised)
    (run : Execution.Derives cfg (.expr st cx expr out))
    (code : expr.val = .node "spec_object_put_5" [raised.val]) :
    out = raised := by
  by_cases same : ActualOut (.expr st cx expr out)
  · change outAt expr.val = Concrete.present out.val at same
    rw [code] at same
    change Concrete.present raised.val = Concrete.present out.val at same
    exact Subtype.ext (singleton (T.node.inj same).2).symm
  cases run with
  | @infer _ xs rule children =>
    have tag : (payload (.expr st cx expr out)).tag = "spec_object_put_5" := congrArg T.tag code
    have restricted := execution_matching rule (by rw [tag]; decide) same
      (i := 13) (by rw [tag]; decide +kernel)
    have view : Property.Step cfg .spec_object_put_5 (.expr st cx expr out) :=
      Property.family13 restricted children code
    cases view with
    | red_spec_object_put_5_return _ t _ rv =>
      exact False.elim (Setter.no_return (s:=t.val) (r:=rv.val) h
        (singleton (unwrap r849 code).2))

theorem Setter.jump (h : Receiver.Jump raised) :
    Execution.Derives cfg (.expr st cx (F.spec_object_put_5_1 raised) out) ↔
      out = raised := by
  have raw : (F.spec_object_put_5_1 raised).val =
      .node "spec_object_put_5" [raised.val] := node_eq r849 (single_ok h.clean)
  refine ⟨fun run => Setter.propagate h run raw,?_⟩
  rintro rfl
  refine .red_expr_abort _ _ _ _ ?_ h.abort ?_
  · apply Subtype.ext
    change op {} "out_of_ext_expr" [(F.spec_object_put_5_1 _).val] = op {} "Some" [_]
    rw [raw,node_eq r70 (single_ok h.clean)]
    exact compute_eq r375 (single_ok (by simp [T.ok,h.clean])) rfl
  · change ¬ op {} "abort_intercepted_expr" [(F.spec_object_put_5_1 _).val] = yes
    rw [raw,compute_eq (v := no) r75 (single_ok (by simp [T.ok,h.clean])) rfl]
    exact fun eq => nomatch eq

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Setter.no_return
#print axioms JsProof.JSCert.Source.Setter.propagate
#print axioms JsProof.JSCert.Source.Setter.jump
