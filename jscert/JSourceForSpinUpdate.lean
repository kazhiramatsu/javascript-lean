import JSourceForSpinTest

/-! An update keeps its effects and discards only its ordinary result. -/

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

open Typed.Invariant.Script
open Switch (Exact fields5 fields6)
open ForLoop (no_init no_init_clean)
variable {labs : E (.seq .t_label)} {p : E .t_stat} {guard change : E (.opt .t_expr)}
  {m slot : E .t_resvalue} {record : E .t_res} {prior : E .t_out} {r : T} {n : Nat}
open ForLoop (some_clean some_value optional_inj receipt_clean invert false_receipt reply_ok)
open Local (Evaluation)
variable {next : E .t_state} {atomExpr observed : T}

theorem Spin.increment_tail (hl : labs.val.ok = true) (hm : m.val.ok = true)
    (hg : guard.val.ok = true) (hp : p.val.ok = true)
    (h : Evaluation cfg st cx atomExpr next observed)
    (run : Control.Bounded cfg (n+1) (.stat st cx (F.stat_for_9_6 labs m guard h.expr (F.ret_2 next h.data) p) out)) :
    Control.Bounded cfg n (.stat next cx (F.stat_for_2_5 labs m guard (F.Some_1 h.expr) p) out) := by
  refine Spin.direct run (node_eq r929 (Switch.Defaults.six hl hm hg h.source.clean (reply_ok h) hp))
    (by decide) (tagged := .stat_for_9) rfl
    (by rw [ret_value (w := h.data) h.final h.result]; rfl) ?_
  intro term code rule
  cases rule with
  | red_stat_for_9 _ s _ _ _ _ _ _ _ _ child =>
    obtain ⟨rfl,rfl,rfl,rfl,receipt,rfl⟩ := fields6 (unwrap r929 code).2
    have store := (Branch.read_vret ((congrArg Subtype.val receipt).trans
      (ret_value (w := h.data) h.final h.result))).1
    cases (show s = next from Subtype.ext store)
    exact child

theorem Spin.increment (hl : labs.val.ok = true) (hm : m.val.ok = true)
    (hg : guard.val.ok = true) (hp : p.val.ok = true)
    (h : Evaluation cfg st cx atomExpr next observed)
    (run : Control.Bounded cfg (n+1) (.stat st cx (F.stat_for_8_5 labs m guard (F.Some_1 h.expr) p) out)) :
    Control.Bounded cfg n (.stat next cx (F.stat_for_2_5 labs m guard (F.Some_1 h.expr) p) out) := by
  refine Spin.direct run (node_eq r928 (Catch.five_ok hl hm hg (some_clean h.source.clean) hp))
    (by decide) (tagged := .stat_for_8) rfl rfl ?_
  intro term code rule
  cases rule with
  | red_stat_for_8_none =>
    have clash := (fields5 (unwrap r928 code).2).2.2.2.1
    exact False.elim (none_ne_some ((congrArg Subtype.val clash).trans (some_value h.source.clean)))
  | red_stat_for_8_some _ _ _ _ _ _ _ _ receipt read child =>
    obtain ⟨rfl,rfl,rfl,same,rfl⟩ := fields5 (unwrap r928 code).2
    cases optional_inj (e := h.expr) h.source.clean same
    have eq : receipt = F.ret_2 next h.data := Subtype.ext
      ((h.force read.erase rfl).trans (ret_value (w := h.data) h.final h.result).symm)
    rw [eq] at child
    exact Spin.increment_tail hl hm hg hp h child.grow

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Spin.increment_tail
#print axioms JsProof.JSCert.Source.Spin.increment
