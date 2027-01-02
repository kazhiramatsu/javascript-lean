import FlowClassStringCustomUse

/-! Both the declaration relation and the concrete checker now require identical allocation. The separate linked interpretation records the earlier, weaker postcondition. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringCustom.CustomFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence machine insist expectTrue Confirms)
open StringScripts (World State getter proto)
open StringScripts.StringFlow (V fire fires)
open StringOverride (Declared declare)
open StringOverride.OverrideFlow (allocate allocate_iff)
open StringFactory (keys)

def LinkedRun (p : Program) := ∃ a u, Trace a p u

def Complete (p : Program) := ∃ u, Trace {} p u

abbrev Accepted := Complete

theorem complete_iff {p} : Complete p ↔ Verified p := by
  constructor
  · rintro ⟨u,ran⟩
    obtain ⟨i,f,c,t,first,hit,seen⟩ := trace_iff.mp ran
    obtain ⟨g,base,writes⟩ := prepare_iff.mp first
    exact ⟨i,g,f,c,t,u,base,writes,hit,seen⟩
  rintro ⟨i,g,f,c,t,u,base,writes,hit,seen⟩
  exact ⟨u,trace_iff.mpr ⟨i,f,c,t,prepare_iff.mpr ⟨g,base,writes⟩,hit,seen⟩⟩

theorem accepted_iff {p} : Accepted p ↔ check p = true := by
  constructor
  · rintro ⟨u,ran⟩
    rw [check,canonical_trace.mp ran]
    rfl
  intro ok
  cases run : execute p with
  | none => rw [check,run] at ok; cases ok
  | some u => exact ⟨u,canonical_trace.mpr run⟩

theorem check_iff {p} : check p = true ↔ Verified p :=
  accepted_iff.symm.trans complete_iff

theorem forget {p} : Accepted p → LinkedRun p :=
  fun ⟨u,ran⟩ => ⟨{},u,ran⟩

end JsProof.Test262.StringCustom.CustomFlow
