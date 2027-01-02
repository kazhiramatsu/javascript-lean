import FlowClassWordDeliver

/-! Apply the pending lastIndex operation before delivering the result.
    Both witnesses refer to the same intermediate heap. -/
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

def commit (p : Padding) (g : Bool) (r : Reply) : Code Unit :=
  (update r.write).bind fun _ => deliver p g r.item

def Effects (v : V) (g : Bool) (c : Cursor) (h : World) (r : Reply) (t : World) :=
  ∃ w, Updated v c h r.write r.after w ∧ Delivered g w r.item t

theorem commit_iff (live : Live v c h) (valid : c.valid g s) (step : Step g s c r) :
    (∃ p, Runs machine (commit p g r) h () t) ↔ Effects v g c h r t := by
  constructor
  · rintro ⟨p,ran⟩
    obtain ⟨_,w,wrote,out⟩ := Runs.bind_iff.mp ran
    exact ⟨w,(update_iff live valid step).mp wrote,(deliver_iff step).mp ⟨p,out⟩⟩
  rintro ⟨w,wrote,out⟩
  obtain ⟨p,ran⟩ := (deliver_iff step).mpr out
  exact ⟨p,.bind (written wrote).1 ran⟩

theorem maintained (ok : Effects v g c h r t) : Live v r.after t := by
  obtain ⟨_,write,out⟩ := ok
  exact preserved (written write).2 out

end JsProof.Test262.RegExpWord.WordFlow
