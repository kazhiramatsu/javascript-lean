import FlowClassStringSearchTerm

/-! Use the same operation plan under both numeric policies. Preserve
    the ES2025 bound on the start position for StringLastIndexOf. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.StringSearch.SearchFlow
open Objects
open Flow.Linear (effect sequence fetch insist machine emit expectTrue Confirms)
open Flow.Linear.Query (Reads)
open Flow.Linear.Gate (receiving allowed allow found given)
open Flow.Linear.Commands (receipt)
open Values (Text Datum Number)
open StringScripts (World Argument Statement initial)
open StringScripts.StringFlow (Code plain plain_models)

theorem compatible_iff {a args} : compatible a args = true ↔ EndSafe a args := by
  refine ⟨compatible_sound,?_⟩
  intro safe
  cases safe with
  | undef | null => rfl
  | evidence all =>
    exact decide_eq_true (Nat.le_trans (Nat.le_add_left ..) (all .nan))

theorem permits_iff {s} : permits s = true ↔ Admitted s := by
  refine ⟨admitted,?_⟩
  intro accepted
  cases s with
  | invoke =>
    rw [permits]
    split
    next last => exact compatible_iff.mpr (accepted last)
    next => rfl
  | _ => rfl

theorem models : Flow.StringPlan.Models plain library.ops := plain_models

def execute (d : Domain) (h : World) (x : Term) : Option World := do
  let s ← reduce d h x
  if permits s then StringScripts.step library h s else none

def command (d : Domain) (x : Term) : Code Unit :=
  (term d x).bind fun s =>
    insist (permits s) (StringScripts.StringFlow.command plain library s)

theorem command_effect (d x h) : effect (command d x) h = (execute d h x).map receipt := by
  rw [command,execute]
  apply Flow.Linear.Gate.after (term_effect d x h)
  intro s
  cases permits s
  · rfl
  exact StringScripts.StringFlow.command_effect models _ _

theorem command_iff {x h t} :
    Flow.Runs machine (command .precise x) h () t ↔
    ∃ s, Expands h x s ∧ Admitted s ∧ StringScripts.Step library h s t := by
  rw [Flow.Linear.Commands.exact_run (command_effect ..),execute,Option.bind_eq_bind,
    Assign.bind_some_iff]
  constructor
  · rintro ⟨s,expanded,ok⟩
    split at ok
    next allowed => exact ⟨s,precise_iff.mp expanded,admitted allowed,StringScripts.step_sound ok⟩
    next => cases ok
  · rintro ⟨s,expanded,entry,seen⟩
    exact ⟨s,precise_iff.mpr expanded,by
      rw [ite_eq_left (permits_iff.mpr entry)]
      exact StringScripts.StringFlow.step_iff.mpr seen⟩

theorem cons_eq (h x xs) : run h (x :: xs) =
    (execute .bounded h x >>= fun t => run t xs) := by
  rw [run,execute,bounded_eq]
  cases expand h x with
  | none => rfl
  | some s =>
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    cases permits s <;> rfl

end JsProof.Test262.StringSearch.SearchFlow
