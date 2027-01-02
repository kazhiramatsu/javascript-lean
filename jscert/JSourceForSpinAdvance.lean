import JSourceForSpinEntry

/-! Normal results and matching continues force the update path. -/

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

theorem Spin.no_break (hl : labs.val.ok = true) (hm : m.val.ok = true)
    (hg : guard.val.ok = true) (hc : change.val.ok = true) (hp : p.val.ok = true)
    (hr : record.val.ok = true)
    (miss : F.res_type_1 record ≠ F.restype_break_0 ∨ ¬ holds (F.res_label_in_2 record labs))
    (run : Control.Bounded cfg (n+1) (.stat st cx (F.stat_for_6_6 labs m guard change p record) out)) :
    Control.Bounded cfg n (.stat st cx (F.stat_for_7_6 labs m guard change p record) out) := by
  refine Spin.direct run (node_eq r926 (Switch.Defaults.six hl hm hg hc hp hr))
    (by decide) (tagged := .stat_for_6) rfl rfl ?_
  intro term code rule
  cases rule with
  | red_stat_for_6_break _ _ _ _ _ _ _ _ hit =>
    obtain ⟨rfl,_,_,_,_,rfl⟩ := fields6 (unwrap r926 code).2
    exact False.elim (miss.elim (fun h => h hit.1) (fun h => h hit.2))
  | red_stat_for_6_not_break _ _ _ _ _ _ _ _ _ _ child =>
    obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := fields6 (unwrap r926 code).2
    exact child

theorem Spin.progress (hl : labs.val.ok = true) (hm : m.val.ok = true)
    (hg : guard.val.ok = true) (hc : change.val.ok = true) (hp : p.val.ok = true)
    (hr : record.val.ok = true)
    (hit : F.res_type_1 record = F.restype_normal_0 ∨
      F.res_type_1 record = F.restype_continue_0 ∧ holds (F.res_label_in_2 record labs))
    (run : Control.Bounded cfg (n+1) (.stat st cx (F.stat_for_7_6 labs m guard change p record) out)) :
    Control.Bounded cfg n (.stat st cx (F.stat_for_8_5 labs m guard change p) out) := by
  refine Spin.direct run (node_eq r927 (Switch.Defaults.six hl hm hg hc hp hr))
    (by decide) (tagged := .stat_for_7) rfl rfl ?_
  intro term code rule
  cases rule with
  | red_stat_for_7_abort _ _ _ _ _ _ _ _ abrupt miss =>
    obtain ⟨rfl,_,_,_,_,rfl⟩ := fields6 (unwrap r927 code).2
    rcases hit with normal | skip
    · exact False.elim (abrupt normal)
    · exact False.elim (miss.elim (fun h => h skip.1) (fun h => h skip.2))
  | red_stat_for_7_continue _ _ _ _ _ _ _ _ _ _ child =>
    obtain ⟨rfl,rfl,rfl,rfl,rfl,_⟩ := fields6 (unwrap r927 code).2
    exact child

theorem Spin.no_update (hl : labs.val.ok = true) (hm : m.val.ok = true)
    (hg : guard.val.ok = true) (hp : p.val.ok = true)
    (run : Control.Bounded cfg (n+1) (.stat st cx (F.stat_for_8_5 labs m guard F.None_0 p) out)) :
    Control.Bounded cfg n (.stat st cx (F.stat_for_2_5 labs m guard F.None_0 p) out) := by
  refine Spin.direct run (node_eq r928 (Catch.five_ok hl hm hg no_init_clean hp))
    (by decide) (tagged := .stat_for_8) rfl rfl ?_
  intro term code rule
  cases rule with
  | red_stat_for_8_none _ _ _ _ _ _ _ child =>
    obtain ⟨rfl,rfl,rfl,_,rfl⟩ := fields5 (unwrap r928 code).2
    exact child
  | red_stat_for_8_some =>
    have clash := (fields5 (unwrap r928 code).2).2.2.2.1
    exact False.elim (some_ne_none ((congrArg Subtype.val clash).trans no_init))

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Spin.no_break
#print axioms JsProof.JSCert.Source.Spin.progress
#print axioms JsProof.JSCert.Source.Spin.no_update
