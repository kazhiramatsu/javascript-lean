import FlowClassWordEffects

/-! The exact returned reply and the heap after all reads agree with
    Applied. The padding captures exactly the freedom of Created. -/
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

def turn (p : Padding) (v : V) (g : Bool) (s : Text) (c : Cursor) : Code Reply :=
  (next v g s c).bind fun r =>
    (commit p g r).bind fun _ => .done r

theorem applied_iff (live : Live v c h) (small : s.length ≤ ArraySearch.limit)
    (valid : c.valid g s) :
    (∃ p, Runs machine (turn p v g s c) h r t) ↔ Applied v g s c h r t := by
  constructor
  · rintro ⟨p,run⟩
    obtain ⟨reply,_,head,tail⟩ := Runs.bind_iff.mp run
    obtain ⟨step,rfl⟩ := (next_iff live small valid).mp head
    obtain ⟨_,_,afterWrite,done⟩ := Runs.bind_iff.mp tail
    cases done
    have effects := (commit_iff live valid step).mp ⟨p,afterWrite⟩
    exact ⟨live.method,rfl,consulted live small valid,step,effects,maintained effects⟩
  intro hit
  obtain ⟨p,run⟩ := (commit_iff live valid hit.matching).mpr hit.effects
  exact ⟨p,.bind ((next_iff live small valid).mpr ⟨hit.matching,rfl⟩) (.bind run .done)⟩

theorem yielded_state (live : Live v c h) (small : s.length ≤ ArraySearch.limit)
    (valid : c.valid g s) (ok : Runs machine (turn pad v g s c) h r t) :
    r.after.valid g s ∧ Live v r.after t := by
  have seen := (applied_iff live small valid).mp ⟨pad,ok⟩
  exact ⟨seen.matching.stable,seen.preserved⟩

end JsProof.Test262.RegExpWord.WordFlow
