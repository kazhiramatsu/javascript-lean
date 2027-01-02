import FlowClassPlainStart
import FlowClassStringPatternBorrowEntry

/-! Resolve String and perform conversion before a possible boxing step.
    Borrowed Boolean methods are copied with ordinary get and set. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringReplacePlain.PlainFlow
open Objects
open Values (Text Datum)
open Flow (Runs)
open Flow.Linear (effect sequence machine expectTrue Confirms)
open StringScripts (World State operations)
open StringScripts.StringFlow (Code V OutcomeCode)
open RegExpMatch.AccessFlow (checked check_effect resolves path path_effect)
open StringPatternBorrow (Frame initial)
open StringPatternOrder (receiver)
open RegExpIterator (globalId)
open PrimitiveHome (key)

open StringPattern.PatternFlow (convert convert_iff)
open StringPatternPair.PairFlow (finishPlan finish_iff)
open StringPatternBorrow.BorrowFlow (boxFrame copy_iff)

def cast (v : V) (b : Bool) : Code Frame :=
  (path [StringPattern.stringBinding]).bind fun _ =>
    (convert v).bind fun s => (finishPlan s b).bind fun a => .done (receiver a)

theorem cast_iff {x b h f u} : Runs machine (cast x b) h f u ↔ Stringified h x b f u := by
  rw [cast,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨⟨⟩,_,found,rest⟩
    obtain ⟨read,rfl⟩ := (path_effect ..).run.mp found
    obtain ⟨s,t,conv,rest⟩ := Flow.Runs.bind_iff.mp rest
    obtain ⟨v,w,made,done⟩ := Flow.Runs.bind_iff.mp rest
    cases done
    exact ⟨resolves.mp read,s,t,v,convert_iff.mp conv,finish_iff.mp made,rfl⟩
  rintro ⟨read,s,t,v,conv,made,rfl⟩
  exact ⟨(),h,(path_effect ..).run.mpr ⟨resolves.mpr read,rfl⟩,
    .bind (convert_iff.mpr conv) (.bind (finish_iff.mpr made) .done)⟩

theorem borrowed_iff {h f t} :
    Runs machine (boxFrame .replace .boolean) h f t ↔ Received h .borrowed f t := by
  rw [boxFrame,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨⟨⟩,_,found,rest⟩
    obtain ⟨read,rfl⟩ := (path_effect ..).run.mp found
    obtain ⟨v,_,made,rest⟩ := Flow.Linear.joined.mp rest
    rw [StringScripts.StringFlow.basic_effect] at made
    cases v with
    | object i =>
      obtain ⟨_,_,put,done⟩ := Flow.Runs.bind_iff.mp rest
      cases done
      exact .borrowed (resolves.mp read) made (copy_iff.mp put)
    | _ => cases rest
  intro input
  cases input with
  | borrowed found made put =>
    refine ⟨(),h,(path_effect ..).run.mpr ⟨resolves.mpr found,rfl⟩,?_⟩
    refine Flow.Linear.joined.mpr ⟨_,_,(StringScripts.StringFlow.basic_effect ..).trans made,?_⟩
    exact .bind (copy_iff.mpr put) .done

end JsProof.Test262.StringReplacePlain.PlainFlow
