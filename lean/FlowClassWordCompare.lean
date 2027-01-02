import FlowClassWordWalk

/-! Replay each comparison against the heap and cursor produced by its
    predecessor. The two execution relations agree even on the final heap. -/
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

theorem history_iff (live : Live v c h) (small : s.length ≤ ArraySearch.limit)
    (valid : c.valid g s) : History v g s c h xs t ↔ Compared v g s c h xs t := by
  induction xs generalizing h c with
  | nil =>
    constructor
    · rintro ⟨p,run⟩
      rw [Flow.VM.execution_iff,walk,Runs.bind_iff] at run
      obtain ⟨r,_,step,last⟩ := run
      obtain ⟨⟨eq,filled⟩,rfl⟩ := stop_iff.mp last
      exact .stop ((applied_iff live small valid).mp ⟨_,step⟩) eq filled
    intro seq
    cases seq with
    | stop step eq filled =>
      obtain ⟨p,ran⟩ := (applied_iff live small valid).mpr step
      exact ⟨[p],Flow.VM.execution_iff.mpr
        (.bind ran (stop_iff.mpr ⟨⟨eq,filled⟩,rfl⟩))⟩
  | cons m rest ih =>
    constructor
    · rintro ⟨p,run⟩
      rw [Flow.VM.execution_iff,walk,Runs.bind_iff] at run
      obtain ⟨r,w,step,tail⟩ := run
      have move := (applied_iff live small valid).mp ⟨_,step⟩
      obtain ⟨_,_,check,last⟩ := Runs.bind_iff.mp tail
      obtain ⟨actual,hit,seen,rfl⟩ := match_iff.mp check
      exact .yieldOne move hit seen ((ih move.preserved move.matching.stable).mp
        ⟨_,Flow.VM.execution_iff.mpr last⟩)
    intro seq
    cases seq with
    | yieldOne move hit seen tail =>
      obtain ⟨p,ran⟩ := (applied_iff live small valid).mpr move
      obtain ⟨ps,trace⟩ := (ih move.preserved move.matching.stable).mpr tail
      exact ⟨p::ps,Flow.VM.execution_iff.mpr
        (.bind ran (.bind (match_iff.mpr ⟨_,hit,seen,rfl⟩) (Flow.VM.execution_iff.mp trace)))⟩

theorem validates (live : Live v c h) (small : s.length ≤ ArraySearch.limit)
    (valid : c.valid g s) :
    (∃ t, History v g s c h xs t) ↔ Strings.WordPattern.validate g s c xs = true := by
  rw [RegExpWord.compare_iff live small valid]
  exact ⟨fun ⟨t,hit⟩ => ⟨t,(history_iff live small valid).mp hit⟩,
    fun ⟨t,hit⟩ => ⟨t,(history_iff live small valid).mpr hit⟩⟩

end JsProof.Test262.RegExpWord.WordFlow
