import JSiteDataRefExpr
import JPreservationInspect

/-!
An expression statement that obtains a concrete property reference and
reads its value normally has that same observable completion on every run.
-/
namespace JsProof.JSCert.Typed.Invariant.PropertyRef
open Concrete Total Total.Heap Values Window
set_option maxRecDepth 18000
set_option maxHeartbeats 125000
set_option backward.match.sparseCases false
set_option Elab.async false
attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {s m t : State} {cfg : Input} {ctx : Typed.Context} {v : Objects.Value}
  {k : E .t_string} {l : E .t_object_loc} {i : Nat} {word : Text} {strict : Bool}
  {e : E .t_expr} {code : E .t_ext_stat} {out : E .t_out} 

theorem returned {x y a b : T} (h : op {} "ret" [x,y] = answer a b) :
    x = a ∧ y = b := by
  rw [compute_eq (v := answer x y) r486 (node_inputs h) rfl] at h
  exact pair_args (T.node.inj h).2

theorem complete (ht : t.val.ok = true)
    (run : Execution.Derives cfg (.stat s ctx code out))
    (shape : code.val = .node "stat_expr_1" [answer t.val (.val v)]) :
    out.val = normalOut t.val (.val v) := by
  rcases Control.reveal run shape (by decide) with bad | direct
  · exact False.elim (bad.invalid (by rw [shape]; rfl))
  cases direct with
  | red_stat_expr_1 _ later _ item =>
    obtain ⟨same,eq⟩ := returned (x:=later.val) (y:=item.val) (singleton (unwrap r919 shape).2)
    have last : later = t := Subtype.ext same
    subst later
    exact out_eq ht eq

theorem statement (addr : l.val = loc i) (name : k.val = units word)
    (expr : e.val.ok = true) (hm : m.val.ok = true) (ht : t.val.ok = true)
    (target : ∀ o, Execution.Derives cfg (.expr s ctx e o) →
      o.val = normalOut m.val (raw i word strict))
    (only : ∀ o, Execution.Derives cfg (.expr m ctx (F.spec_object_get_2 l k) o) →
      o.val = normalOut t.val (.val v))
    (run : Execution.Derives cfg (.stat s ctx code out))
    (shape : code.val = .node "stat_expr" [e.val]) :
    out.val = normalOut t.val (.val v) := by
  rcases Control.reveal run shape (by decide) with bad | direct
  · exact False.elim (bad.invalid (by rw [shape]; rfl))
  cases direct with
  | red_stat_expr _ _ val _ ans eval cont =>
    have same : val = e := Subtype.ext (singleton (unwrap r918 shape).2)
    subst val
    have reply := expression addr name hm ht target only eval (node_eq (xs:=[e.val]) r724 (single_ok expr))
    apply complete ht cont
    change op {} "stat_expr_1" [ans.val] = _
    rw [reply]
    exact node_eq r919 (single_ok (by simp [answer,T.ok,ht]))

end JsProof.JSCert.Typed.Invariant.PropertyRef
