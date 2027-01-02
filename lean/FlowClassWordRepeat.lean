import FlowClassWordDone

/-! Call next again from the completed phase after compareIterator.
    The postcondition ties both allocations to this VM run. -/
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

def double (p : Schedule) (pad : Padding) (v : V) (g : Bool) (s : Text)
    (xs : List Match) : Code Reply :=
  (walk p v g s (.ready 0) xs).bind fun _ => turn pad v g s .completed

def Twice (v : V) (g : Bool) (s : Text) (h : World) (xs : List Match) (t : World) :=
  ∃ p pad, Runs machine (double p pad v g s xs) h done t

theorem twice_iff (live : Live v (.ready 0) h) (small : s.length ≤ ArraySearch.limit) :
    Twice v g s h xs t ↔
      ∃ w, Compared v g s (.ready 0) h xs w ∧ Applied v g s .completed w done t := by
  constructor
  · rintro ⟨p,pad,ok⟩
    obtain ⟨_,w,first,last⟩ := Runs.bind_iff.mp ok
    have run := (history_iff live small (Strings.WordPattern.initial g s)).mp
      ⟨p,Flow.VM.execution_iff.mpr first⟩
    exact ⟨w,run,(applied_iff (ended run).1 small (by trivial)).mp ⟨pad,last⟩⟩
  rintro ⟨w,run,last⟩
  obtain ⟨p,first⟩ := (history_iff live small (Strings.WordPattern.initial g s)).mpr run
  obtain ⟨pad,more⟩ := (applied_iff (ended run).1 small (by trivial)).mpr last
  exact ⟨p,pad,.bind (Flow.VM.execution_iff.mp first) more⟩

theorem two_objects (live : Live v (.ready 0) h) (small : s.length ≤ ArraySearch.limit)
    (ok : Twice v g s h xs t) :
    ∃ w i j, i ≠ j ∧ w.node i = some (IteratorResult.object 0 .undef true) ∧
      IteratorResult.Created w 0 .undef true j t ∧
      t.node i = some (IteratorResult.object 0 .undef true) := by
  obtain ⟨w,run,last⟩ := (twice_iff live small).mp ok
  exact ⟨w,distinct run last⟩

end JsProof.Test262.RegExpWord.WordFlow
