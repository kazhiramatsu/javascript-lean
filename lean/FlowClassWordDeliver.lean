import FlowClassWordCreate

/-! A failed search delivers undefined and a done flag. A match uses a
    separate result holder referencing the fresh array, with done false. -/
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

def deliver (p : Padding) (g : Bool) : Item → Code Unit
  | .undefined => output p .undef true
  | .result m =>
    match m.entries with
    | [[u]] => produce p m.subject g m.index u
    | _ => .blocked "expected a single word character"

theorem deliver_iff (step : Step g s c r) :
    (∃ p, Runs machine (deliver p g r.item) h () t) ↔ Delivered g h r.item t := by
  cases item : r.item with
  | undefined =>
    constructor
    · intro run; exact .endOfInput (output_iff.mp run)
    intro ok
    cases ok with | endOfInput reply => exact output_iff.mpr reply
  | result m =>
    obtain ⟨_,i,u,_,first,rfl,_⟩ := step.confirmed item
    exact produced (character first.character)

theorem preserved {item} (live : Live v c h) (seen : Delivered g h item t) : Live v c t := by
  cases seen with
  | endOfInput made => exact retained live made
  | @matched s i u _ _ _ made _ _ _ reply _ =>
    have kept := live.allocated (array s i u)
    rw [made] at kept
    exact retained kept reply

end JsProof.Test262.RegExpWord.WordFlow
