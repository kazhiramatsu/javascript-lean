import JSourceRefObserve

/-! Recompose the source expression without assuming that either operand
    is a pure literal. The left reference survives any state change made
    by evaluation of the right operand. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 4200000
set_option maxRecDepth 19000
set_option Elab.async false
set_option autoImplicit false

namespace JsProof.JSCert.Source
open Concrete Typed Values
open Objects hiding Value
open Typed.Total Typed.Total.Heap Typed.Invariant Typed.Invariant.Window
open Typed.Invariant.Script.Global hiding Key
open Typed.Invariant.Control Typed.Routing

attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Input} {cx : E .t_execution_ctx} {out : E .t_out}

open JsProof.Test262

open JsProof.Test262.BoxedBrand (freshId)
variable {mode : Bool} {post : E .t_state}

variable {enabled : Bool} {call : Calls BoxedBrand.State} {i : Nat}

variable {word : Text} {st entry : E .t_state} {addr : E .t_object_loc}
  {r : E .t_ref} {a : E .t_resvalue} {v : E .t_value} {key : E .t_string}
  {b : E .t_bool} {e : E .t_ext_expr}

variable {lhs rhs : E .t_expr} {k : Judgment → Prop}

def ObjectRef.Before (k : Judgment → Prop) (cfg : Input) (entry : E .t_state)
    (cx : E .t_execution_ctx) (lhs rhs : E .t_expr) (out : E .t_out) :=
  ∃ (st : E .t_state) (a : E .t_resvalue) (value : E (.reply .t_value)),
    Execution.Derives cfg (.expr entry cx lhs (F.out_ter_2 st a)) ∧
    Execution.Derives cfg (.spec st cx (F.spec_expr_get_value_1 rhs) value) ∧
    k (.expr st cx (F.expr_assign_4_2 a value) out)

theorem ObjectRef.first (left : Local.Target cfg entry cx lhs.val st a.val)
    (current : StateOK st.val) (good : rhs.val.ok = true) :
    Execution.Derives cfg (.expr entry cx (F.expr_assign_3 lhs F.None_0 rhs) out) ↔
      ObjectRef.Before (Execution.Derives cfg) cfg entry cx lhs rhs out := by
  constructor
  · intro run
    have code := Local.assign_eq (lhs:=lhs) (rhs:=rhs) left.source.clean good
    change (F.expr_assign_3 lhs F.None_0 rhs : E .t_ext_expr).val = _ at code
    generalize (F.expr_assign_3 lhs F.None_0 rhs : E .t_ext_expr) = e at run code
    cases Local.at_expr_assign run code (quiet rfl) with
    | red_expr_assign _ _ opt l x _ seen read tail =>
      obtain ⟨start,none,input⟩ := triple (unwrap r215 code).2
      have prior := left.response.force read start
      have key : Normal st.val a.val := .reference left.reference
      have next : (F.expr_assign_1_3 seen opt x).val =
          .node "expr_assign_1" [normalOut st.val a.val,absent,rhs.val] := by
        change op {} _ [seen.val,opt.val,x.val] = _
        rw [prior,none,input]
        exact node_eq r216 (three_ok (Outcome.clean (.terminated current (.normal key)))
          (Typed.Invariant.Source.clean (.none (a := .t_binary_op))) good)
      generalize F.expr_assign_1_3 seen opt x = expr at next tail
      cases Local.at_expr_assign_1 tail next (quiet_normal rfl current key) with
      | red_expr_assign_1_compound =>
        exact False.elim (some_ne_none (triple (unwrap r216 next).2).2.1)
      | red_expr_assign_1_simple _ now _ ref term value _ fetched last =>
        obtain ⟨trace,_,exprEq⟩ := triple (unwrap r216 next).2
        rw [show term = rhs from Subtype.ext exprEq] at fetched
        exact ⟨now,ref,value,(left.response.iff (e:=lhs) rfl).mpr trace,fetched,last⟩
  · rintro ⟨now,ref,value,read,fetched,last⟩
    exact .red_expr_assign _ _ _ _ _ _ _ read
      (.red_expr_assign_1_simple _ _ _ _ _ _ _ fetched last)

theorem ObjectRef.before (left : Local.Target cfg entry cx lhs.val st a.val)
    (right : Local.Evaluation cfg st cx rhs.val post v.val) :
    ObjectRef.Before k cfg entry cx lhs rhs out ↔
      k (.expr st cx (F.expr_assign_4_2 a (F.ret_2 post v)) out) := by
  have key : Normal st.val a.val := .reference left.reference
  constructor
  · rintro ⟨now,ref,value,read,fetched,last⟩
    have prior := left.response.force read rfl
    obtain ⟨same,slot⟩ := Shape.read_slot ref.property key right.state prior
    rw [show now = st from Subtype.ext same] at fetched last
    have got : value = F.ret_2 post v := Subtype.ext
      ((right.force fetched rfl).trans (ret_value right.final right.result).symm)
    rw [got,show ref = a from Subtype.ext slot] at last
    exact last
  · intro last
    exact ⟨st,a,F.ret_2 post v,(left.response.iff (e:=lhs) rfl).mpr
      (emit_normal right.state key),right.run,last⟩

theorem ObjectRef.source (left : Local.Target cfg entry cx lhs.val st a.val)
    (right : Local.Evaluation cfg st cx rhs.val post v.val) :
    Execution.Derives cfg (.expr entry cx (F.expr_assign_3 lhs F.None_0 rhs) out) ↔
      Execution.Derives cfg (.expr st cx (F.expr_assign_4_2 a (F.ret_2 post v)) out) :=
  (ObjectRef.first left right.state right.source.clean).trans (ObjectRef.before left right)

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.ObjectRef.first
#print axioms JsProof.JSCert.Source.ObjectRef.before
#print axioms JsProof.JSCert.Source.ObjectRef.source
