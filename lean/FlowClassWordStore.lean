import FlowClassWordCursor

/-! A missing write preserves the whole heap. A pending write uses
    Set with the matcher as both the base and receiver. -/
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

def update : Option Number → Code Unit
  | none => .done ()
  | some n =>
    (Flow.OrdinaryAccess.set fire matcherId last (.primitive (.number n))
      (.object matcherId) 1).bind fun
    | .normal true => .done ()
    | _ => .blocked "failed lastIndex write"

theorem written {n d} (ok : Updated v c h n d t) :
    Runs machine (update n) h () t ∧ Live v d t := by
  cases ok with
  | skip _ live => exact ⟨.done,live⟩
  | write wrote live =>
    exact ⟨.bind ((Flow.OrdinaryAccess.set_iff fires ..).mpr (Objects.set_iff.mp wrote))
      .done,live⟩

theorem update_iff (live : Live v c h) (valid : c.valid g s) (step : Step g s c r) :
    Runs machine (update r.write) h () t ↔ Updated v c h r.write r.after t := by
  obtain ⟨w,ok,_⟩ := live.updated valid step
  refine ⟨?_,fun seen => (written seen).1⟩
  intro ran
  have same := (Flow.Linear.runs_iff.mp ran).symm.trans (Flow.Linear.runs_iff.mp (written ok).1)
  cases same
  exact ok

end JsProof.Test262.RegExpWord.WordFlow
