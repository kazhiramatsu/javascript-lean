import FlowClassSearchEffectsStep

/-! The same VM history and final heap witness the file result and the
    per-command derivation for either Script mode. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.SearchEffects.HookFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence fetch insist machine emit isolate)
open Flow.Linear.Query (Reads)
open Flow.Linear.Gate (receiving allowed)
open Flow.Linear.Commands (receipt)
open Objects.ArraySearch (Request Offset)
open Flow.Linear.Gate (allow found)

def Executed (h : Realm) (ss : List Statement) (t : Realm) : Prop :=
  Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (Flow.Series.compile command ss) h)
    (Flow.VM.start (.done ()) t)

theorem append {h left right t} : Executed h (left ++ right) t ↔
    ∃ mid, Executed h left mid ∧ Executed mid right t :=
  Flow.Series.trace_append

theorem executed_iff {h ss t} : Executed h ss t ↔ Sequence h ss t :=
  (Flow.Linear.Commands.series_trace (walk := execute) command_effect
    (fun _ => rfl) (fun _ _ _ => rfl) ss).trans (execute_iff h ss t)

def Checked (ss : List Statement) : Prop :=
  ss.any usesEffects = true ∧ ss.any usesSearch = true ∧ ss.any asserts = true ∧ ∃ t, Executed initial ss t

theorem checked_iff {ss} : Checked ss ↔ Completes ss := by
  constructor
  · rintro ⟨hooks,used,tested,t,ran⟩
    exact ⟨hooks,used,tested,t,executed_iff.mp ran⟩
  · rintro ⟨hooks,used,tested,t,ran⟩
    exact ⟨hooks,used,tested,t,executed_iff.mpr ran⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts ss, LexedWith lexAll strict effective ts ∧ parse ts = some ss ∧ ss ≠ [] ∧ Checked ss

theorem pass_iff {strict effective} :
    Pass strict effective ↔ SearchEffects.Pass strict effective := by
  constructor
  · rintro ⟨ts,ss,lexed,parsed,ne,ran⟩
    exact ⟨ts,ss,lexed,parsed,ne,checked_iff.mp ran⟩
  · rintro ⟨ts,ss,lexed,parsed,ne,ran⟩
    exact ⟨ts,ss,lexed,parsed,ne,checked_iff.mpr ran⟩

end JsProof.Test262.SearchEffects.HookFlow
