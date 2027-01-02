import JSourceDiscardPop
import JPreservationForInitialize

/-! An abrupt initializer bypasses the loop test, update and body, with no hypothesis on their behavior. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 4000000
set_option maxRecDepth 17000
set_option Elab.async false

set_option autoImplicit false

namespace JsProof.JSCert.Source
open Concrete Typed Values
open Objects hiding readDescriptor
open Typed.Total Typed.Total.Heap Typed.Invariant Typed.Invariant.Window
open Typed.Invariant.Script
open Typed.Invariant.Control Typed.Routing
open Restore (readDescriptor)

attribute [local irreducible] JsProof.JSCert.Concrete.op

open Typed.Invariant.Script.DiscardSteps
variable {cfg : Input} {st post : E .t_state} {cx : E .t_execution_ctx}
  {out raised : E .t_out} {expr : E .t_ext_expr}
  {l : E .t_object_loc} {x y : E .t_value} {tail : E (.seq .t_value)}
  {idx : E .t_int}

variable {labs : E (.seq .t_label)} {guard change : E (.opt .t_expr)} {body : E .t_stat}
  {items : E (.seq (.pair .t_string (.opt .t_expr)))}

theorem Discard.init_tail (h : Receiver.Jump raised) (hl : labs.val.ok = true)
    (hg : guard.val.ok = true) (hc : change.val.ok = true) (hb : body.val.ok = true) :
    Switch.Exact cfg st cx (F.stat_for_var_1_5 raised labs guard change body) raised := by
  let code := F.stat_for_var_1_5 raised labs guard change body
  have shape : code.val =
      .node "stat_for_var_1" [raised.val,labs.val,guard.val,change.val,body.val] :=
    node_eq r931 (Catch.five_ok h.clean hl hg hc hb)
  refine Switch.rule shape (by decide) (i := .stat_for_var_1) rfl ?_ ?_ ?_
  · have clean : code.val.ok = true := by simp [shape,T.ok,h.clean,hl,hg,hc,hb]
    refine .red_stat_abort _ _ _ _ ?_ h.abort ?_ ?_
    · apply Subtype.ext
      change op {} "out_of_ext_stat" [code.val] = op {} "Some" [raised.val]
      rw [node_eq r70 (single_ok h.clean)]
      exact compute_eq r378 (single_ok clean) (by rw [shape]; rfl)
    · change ¬ op {} "abort_intercepted_stat" [code.val] = yes
      rw [compute_eq (v := no) r78 (single_ok clean) (by rw [shape]; rfl)]
      exact fun eq => nomatch eq
    · change Execution.canPropagate code
      unfold Execution.canPropagate
      rw [shape]
      rintro (found|found)
      · exact (by decide : ("stat_for_var_1" : String) ≠ "stat_try_1") found.1
      · exact (by decide : ("stat_for_var_1" : String) ≠ "stat_for_5") found.1
  · intro term answer form bypass
    exact Subtype.ext (bypass.selected (by rw [form]; rfl))
  intro term answer form direct
  cases direct with
  | red_stat_for_var_1 _ post _ res _ _ _ _ _ normal _ =>
    exact False.elim (Discard.disjoint (post := post) h normal
      (List.cons.inj (unwrap r931 form).2).1)

theorem Discard.init (h : Receiver.Jump raised) (hl : labs.val.ok = true)
    (hg : guard.val.ok = true) (hc : change.val.ok = true) (hb : body.val.ok = true)
    (hi : items.val.ok = true) (d : Switch.Exact cfg st cx (F.stat_var_decl_1 items) raised) :
    Execution.Derives cfg (.stat st cx (F.stat_for_var_5 labs items guard change body) out) ↔
      out = raised := by
  have exit := Discard.init_tail (cfg := cfg) (st := st) (cx := cx) h hl hg hc hb
  apply Switch.Exact.iff
  refine Switch.direct (node_eq r930 (Catch.five_ok hl hi hg hc hb))
    (by decide) (i := .stat_for_var) rfl rfl
    (.red_stat_for_var _ _ _ _ _ _ _ _ _ d.run exit.run) ?_
  intro term answer form direct
  cases direct with
  | red_stat_for_var _ _ _ _ _ _ _ _ _ read child =>
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := Switch.fields5 (unwrap r930 form).2
    rw [d.unique read] at child
    exact exit.unique child

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Discard.init_tail
#print axioms JsProof.JSCert.Source.Discard.init
