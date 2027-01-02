import FlowClassWordCompare

/-! A completed comparison has just consumed a done result. An extra
    next on the exhausted generator allocates a different object and
    preserves the one from the comparison. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpWord.WordFlow
open Objects
open Values (Text Number)
open Flow (Runs)
open Flow.Linear (machine effect sequence expectTrue Confirms)
open Flow.ResultAllocation (Padding make created_iff)
open RegExpActions.AdvanceFlow (read read_iff)
open Strings.WordPattern (Cursor Reply Step single hit miss done)
open Strings.RegExpIteration (Item Match)
open Strings.Composition (text)
open StringScripts (World State proto)
open StringScripts.StringFlow (Code V allocate fires fire)
open PrimitiveHome (key)
variable {h t : World} {g : Bool} {s : Text} {c : Cursor} {r : Reply} {v : V}
  {i u j : Nat} {pad : Padding}
open RegExpSteps.StepFlow (Schedule front)
variable {xs : List Match} {x : Match}

def Ended (v : V) (t : World) :=
  Live v .completed t ∧ ∃ i, t.node i = some (IteratorResult.object 0 .undef true)

theorem ended (ok : Compared v g s c h xs t) : Ended v t := by
  induction ok with
  | stop move item finished =>
    have live := move.preserved
    rw [finished] at live
    obtain ⟨_,_,issued⟩ := move.effects
    rw [item] at issued
    cases issued with
    | endOfInput made =>
      obtain ⟨id,built,_⟩ := made
      exact ⟨live,id,built.2.1⟩
  | yieldOne _ _ _ _ ih => exact ih

theorem completed_allocation (ok : Applied v g s .completed h done t) :
    ∃ i, IteratorResult.Created h 0 .undef true i t := by
  obtain ⟨w,written,delivered⟩ := ok.effects
  cases written with
  | skip =>
    cases delivered with
    | endOfInput made =>
      obtain ⟨id,built,_⟩ := made
      exact ⟨id,built⟩

theorem distinct {w} (ok : Compared v g s c h xs t) (again : Applied v g s .completed t done w) :
    ∃ i j, i ≠ j ∧ t.node i = some (IteratorResult.object 0 .undef true) ∧
      IteratorResult.Created t 0 .undef true j w ∧
      w.node i = some (IteratorResult.object 0 .undef true) := by
  obtain ⟨_,i,old⟩ := ended ok
  obtain ⟨j,fresh⟩ := completed_allocation again
  refine ⟨i,j,?_,old,fresh,fresh.2.2.1 _ _ old⟩
  intro eq
  cases eq
  cases fresh.1.symm.trans old

end JsProof.Test262.RegExpWord.WordFlow
