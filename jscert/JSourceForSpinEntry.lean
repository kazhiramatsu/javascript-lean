import JSourceForInitAgreement
import JPreservationHeight

/-! Finite statement proofs lose height at every control edge. -/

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

theorem Spin.direct {k : String} {xs : List T} {tagged : Control.Tag} {code : E .t_ext_stat}
    {goal : Prop}
    (run : Control.Bounded cfg (n+1) (.stat st cx code out))
    (shape : code.val = .node k xs) (nz : k ≠ "") (i : tag k = tagged)
    (none : outAt (.node k xs) = absent)
    (force : ∀ {z : E .t_ext_stat}, z.val = .node k xs →
      Control.Layer (Control.Bounded cfg n) tagged st cx z out → goal) : goal := by
  rcases run.inspect shape nz with bypass | step
  · exact False.elim (bypass.invalid (shape.symm ▸ none))
  · rw [i] at step
    exact force shape step

theorem Spin.begin_empty (hl : labs.val.ok = true)
    (hg : guard.val.ok = true) (hc : change.val.ok = true) (hp : p.val.ok = true)
    (run : Control.Bounded cfg (n+1) (.stat st cx (F.stat_for_5 labs F.None_0 guard change p) out)) :
    Control.Bounded cfg n (.stat st cx (F.stat_for_2_5 labs F.resvalue_empty_0 guard change p) out) := by
  refine Spin.direct run (node_eq r920 (Catch.five_ok hl no_init_clean hg hc hp))
    (by decide) (tagged := .stat_for) rfl rfl ?_
  intro term code rule
  cases rule with
  | red_stat_for_none _ _ _ _ _ _ _ child =>
    obtain ⟨rfl,_,rfl,rfl,rfl⟩ := fields5 (unwrap r920 code).2
    exact child
  | red_stat_for_some =>
    have clash := (fields5 (unwrap r920 code).2).2.1
    exact False.elim (some_ne_none ((congrArg Subtype.val clash).trans no_init))

theorem Spin.unchecked (hl : labs.val.ok = true)
    (hm : m.val.ok = true) (hc : change.val.ok = true) (hp : p.val.ok = true)
    (run : Control.Bounded cfg (n+1) (.stat st cx (F.stat_for_2_5 labs m F.None_0 change p) out)) :
    Control.Bounded cfg n (.stat st cx (F.stat_for_4_5 labs m F.None_0 change p) out) := by
  refine Spin.direct run (node_eq r922 (Catch.five_ok hl hm no_init_clean hc hp))
    (by decide) (tagged := .stat_for_2) rfl rfl ?_
  intro term code rule
  cases rule with
  | red_stat_for_2_none _ _ _ _ _ _ _ child =>
    obtain ⟨rfl,rfl,_,rfl,rfl⟩ := fields5 (unwrap r922 code).2
    exact child
  | red_stat_for_2_some =>
    have clash := (fields5 (unwrap r922 code).2).2.2.1
    exact False.elim (some_ne_none ((congrArg Subtype.val clash).trans no_init))

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Spin.direct
#print axioms JsProof.JSCert.Source.Spin.begin_empty
#print axioms JsProof.JSCert.Source.Spin.unchecked
