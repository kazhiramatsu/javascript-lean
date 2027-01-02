import JSourceSetterAssign

/-! A failed property assignment propagates the precise completion,
    even when the setter never returns. -/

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
variable {lhs rhs : E .t_expr} {entry after : E .t_state}
  {j : Nat}

theorem Setter.assign_propagate (h : Receiver.Jump raised)
    (run : Execution.Derives cfg (.expr st cx expr out))
    (code : expr.val = .node "expr_assign_5" [x.val,raised.val]) :
    out = raised := by
  by_cases same : ActualOut (.expr st cx expr out)
  · change outAt expr.val = Concrete.present out.val at same
    rw [code] at same
    change Concrete.present raised.val = Concrete.present out.val at same
    exact Subtype.ext (singleton (T.node.inj same).2).symm
  cases run with
  | @infer _ xs rule children =>
    have tag : (payload (.expr st cx expr out)).tag = "expr_assign_5" := congrArg T.tag code
    have restricted := execution_matching rule (by rw [tag]; decide) same
      (i := 11) (by rw [tag]; decide +kernel)
    have view : Local.Step cfg .expr_assign_5 (.expr st cx expr out) :=
      Local.family11 restricted children code
    cases view with
    | red_expr_assign_5_return _ t _ rv _ =>
      exact False.elim (Setter.no_return (s:=t.val) (r:=rv.val) h
        (pair_args (unwrap r221 code).2).2)

theorem Setter.assign_jump (good : x.val.ok = true) (h : Receiver.Jump raised) :
    Execution.Derives cfg (.expr st cx (F.expr_assign_5_2 x raised) out) ↔
      out = raised := by
  have raw : (F.expr_assign_5_2 x raised).val =
      .node "expr_assign_5" [x.val,raised.val] := node_eq r221 (both_ok good h.clean)
  refine ⟨fun run => Setter.assign_propagate h run raw,?_⟩
  rintro rfl
  refine .red_expr_abort _ _ _ _ ?_ h.abort ?_
  · apply Subtype.ext
    change op {} "out_of_ext_expr" [(F.expr_assign_5_2 x _).val] = op {} "Some" [_]
    rw [raw,node_eq r70 (single_ok h.clean)]
    exact compute_eq r375 (single_ok (by simp [T.ok,good,h.clean])) rfl
  · change ¬ op {} "abort_intercepted_expr" [(F.expr_assign_5_2 x _).val] = yes
    rw [raw,compute_eq (v := no) r75 (single_ok (by simp [T.ok,good,h.clean])) rfl]
    exact fun eq => nomatch eq

theorem Setter.exits
    (left : Local.Target cfg entry cx lhs.val st (PropertyRef.raw j word strict))
    (right : Local.Evaluation cfg st cx rhs.val post x.val)
    (ptr : l.val = loc j) (name : key.val = units word)
    (put : ∀ written, Execution.Derives cfg (.expr post cx
      (F.spec_object_put_4 l key x (StringDefine.throwing strict)) written) ↔ written = raised)
    (bad : Receiver.Jump raised) :
    Execution.Derives cfg (.expr entry cx (F.expr_assign_3 lhs F.None_0 rhs) out) ↔
      out = raised :=
  (Setter.after_put left right ptr name put).trans
    (Setter.assign_jump right.result.clean bad)

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Setter.assign_propagate
#print axioms JsProof.JSCert.Source.Setter.assign_jump
#print axioms JsProof.JSCert.Source.Setter.exits
