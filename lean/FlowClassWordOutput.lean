import FlowClassWordStore

/-! Allocate the iterator result separately from its payload. The
    assertion reads done before value and preserves the allocated object. -/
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

def output (p : Padding) (v : V) (done : Bool) : Code Unit :=
  (make p 0 v done).bind fun i =>
    (read i IteratorResult.doneKey (.primitive (.flag done))).bind fun _ =>
      read i IteratorResult.valueKey v

theorem output_iff {flag} :
    (∃ p, Runs machine (output p v flag) h () t) ↔ ObjectReply h t v flag := by
  constructor
  · rintro ⟨p,run⟩
    obtain ⟨id,_,made,rest⟩ := Runs.bind_iff.mp run
    obtain ⟨_,_,first,last⟩ := Runs.bind_iff.mp rest
    obtain ⟨d,rfl⟩ := read_iff.mp first
    obtain ⟨val,rfl⟩ := read_iff.mp last
    exact ⟨id,created_iff.mp ⟨p,made⟩,d,val⟩
  rintro ⟨id,made,d,val⟩
  obtain ⟨p,run⟩ := created_iff.mpr made
  exact ⟨p,.bind run (.bind (read_iff.mpr ⟨d,rfl⟩) (read_iff.mpr ⟨val,rfl⟩))⟩

theorem retained {value flag} (live : Live v c h) (made : ObjectReply h t value flag) :
    Live v c t := by
  obtain ⟨_,ok,_⟩ := made
  have holds := ok.2.2.1
  exact ⟨holds _ _ live.generator,holds _ _ live.owner,holds _ _ live.matcher,
    holds _ _ live.handler,live.builtin⟩

end JsProof.Test262.RegExpWord.WordFlow
