import FlowClassRegExpStepCompare

/-! The ordinary allocator fixes the last heap and the identity of
    every intermediate result, including the one after the last match. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpSteps.StepFlow
open Objects
open Flow (Runs)
open Flow.Linear (machine effect sequence Confirms expectTrue)
open Flow.ResultAllocation (Padding)
open RegExpExec (Phase)
open StringScripts (State World getter)
open StringScripts.StringFlow (Code V fire fires)
open RegExpActions (Reply)
open RegExpActions.AdvanceFlow (observe observe_iff)
open Strings.RegExpIteration (Match)
variable {q : RegExpMatchAll.Result} {phase : Phase} {h t : World}
  {i : ObjectId} {r : Reply} {pad : Padding} {x : Match}

theorem exact_iff {xs} : Sequence q phase [] h xs t ↔ compare q phase h xs = some t := by
  induction xs generalizing phase h with
  | nil =>
    rw [nil_iff,compare]
    constructor
    · rintro ⟨r,step,miss⟩
      obtain ⟨ok,rfl⟩ := advance_exact.mp step
      rw [ok]
      dsimp only [Option.bind_eq_bind,Option.bind_some]
      rw [ite_eq_left miss]
      rfl
    intro done
    obtain ⟨r,step,rest⟩ := Assign.bind_some_iff.mp done
    by_cases miss : r.result = none
    · rw [ite_eq_left miss] at rest
      cases rest
      exact ⟨r,advance_exact.mpr ⟨step,rfl⟩,miss⟩
    rw [ite_eq_right miss] at rest
    cases rest
  | cons x xs ih =>
    rw [cons_iff,compare]
    constructor
    · rintro ⟨r,i,step,hit,valid,tail⟩
      rw [(advance_exact.mp step).1]
      dsimp only [Option.bind_eq_bind,Option.bind_some]
      rw [hit]
      dsimp only
      rw [ite_eq_left (check_iff.mpr valid)]
      exact ih.mp tail
    intro done
    obtain ⟨r,step,rest⟩ := Assign.bind_some_iff.mp done
    cases hit : r.result with
    | none => rw [hit] at rest;cases rest
    | some i =>
      rw [hit] at rest
      dsimp only at rest
      cases yes : checkMatch r.heap i x with
      | false => rw [yes] at rest;cases rest
      | true =>
        rw [ite_eq_left yes] at rest
        exact ⟨r,i,advance_exact.mpr ⟨step,rfl⟩,hit,check_iff.mp yes,ih.mpr rest⟩

end JsProof.Test262.RegExpSteps.StepFlow
