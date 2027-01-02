import FlowClassRegExpUnicodeObject

/-! Require a live array result in the final heap of the same match.
    Brand and field checks then use that identity. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpUnicodeMatch.MatcherFlow
open Objects
open Flow (Runs)
open Flow.Linear (machine effect sequence fetch expectTrue Confirms)
open StringScripts (State World)
open StringScripts.StringFlow (V Code fire fires)
open RegExpCursor (Context prepare Prepared)
open RegExpCursor.CursorFlow (setup setup_iff)
open RegExpMatch.AccessFlow (path_effect resolves)
open Values (Text)
open RegExpItems (driver input start initial path)
open RegExpItems.ItemFlow (table table_valid Native native existsAt exists_effect present
  goals goals_iff goals_effect prepared_iff)
open RegExpUnicode (library)

def classifyResult (c : Context) (p : RegExpItems.Program) : Code ObjectId :=
  (invoke c p).bind fun
  | .normal (.object j) => (existsAt j).bind fun _ => .done j
  | _ => .blocked "expected an array result"

theorem classified {c p h j t} (ready : Native c p.source.flags h) :
    Runs machine (classifyResult c p) h j t ↔
      Objects.RegExpMatches.Executed (library (driver c p.source.flags)) h (.object c.id)
        (input p) (.normal (.object j),t) ∧ RegExpArrayResult.Classified 1 j t := by
  rw [classifyResult,Runs.bind_iff]
  constructor
  · rintro ⟨out,w,call,follow⟩
    rcases out with (_|id|_)|_|_ <;> dsimp only at follow <;> try solve | cases follow
    obtain ⟨_,_,live,done⟩ := Runs.bind_iff.mp follow
    cases done
    obtain ⟨existsNode,rfl⟩ := (exists_effect ..).run.mp live
    obtain ⟨sem,created⟩ := RegExpUnicode.success (intrinsic ready call)
    cases lookup : t.node j with
    | none => rw [lookup] at existsNode; cases existsNode
    | some => exact ⟨sem,RegExpArrayResult.classify created lookup⟩
  rintro ⟨ran,live⟩
  exact ⟨_,_,invoked.mpr ran,.bind ((exists_effect ..).run.mpr ⟨present live,rfl⟩) .done⟩

def result (p : RegExpItems.Program) : Code ObjectId :=
  (RegExpArray.ArrayFlow.create p.source).bind fun c =>
  (setup c.id p.setup).bind fun _ =>
  (RegExpMatch.AccessFlow.path (path c)).bind fun _ =>
  classifyResult c p

theorem result_iff {p j t} : Runs machine (result p) initial j t ↔ Returned p j t := by
  rw [result,Flow.Linear.joined]
  have prior := @native p
  unfold Returned
  generalize eq : start p = pair at prior ⊢
  obtain ⟨c,h⟩ := pair
  have made : effect (RegExpArray.ArrayFlow.create p.source) initial = some (c,h) :=
    (RegExpArray.ArrayFlow.create_effect ..).trans (congrArg some eq)
  constructor
  · rintro ⟨_,_,created,run⟩
    cases created.symm.trans made
    obtain ⟨_,u,prep,more⟩ := Runs.bind_iff.mp run
    obtain ⟨_,_,read,call⟩ := Runs.bind_iff.mp more
    obtain ⟨found,rfl⟩ := (path_effect ..).run.mp read
    exact ⟨_,setup_iff.mp prep,resolves.mp found,
      (classified (prior (setup_iff.mp prep))).mp call⟩
  rintro ⟨u,ready,read,call⟩
  exact ⟨c,h,made,.bind (setup_iff.mpr ready)
    (.bind ((path_effect ..).run.mpr ⟨resolves.mpr read,rfl⟩)
      ((classified (prior ready)).mpr call))⟩

theorem array_origin {p j t} (ok : Returned p j t) : RegExpArrayResult.Classified 1 j t := by
  unfold Returned at ok
  generalize start p = pair at ok
  cases pair
  obtain ⟨_,_,_,_,found⟩ := ok
  exact found

def arrayPlan (p : RegExpItems.Program) := (result p).bind fun i => goals i p.goals

def ArrayTrace (p : RegExpItems.Program) := ∃ t, Flow.VM.Trace Flow.Linear.expansion
  (Flow.VM.start (arrayPlan p) initial) (Flow.VM.start (.done ()) t)

theorem array_iff {p} : ArrayTrace p ↔ VerifiedArray p := by
  constructor
  · rintro ⟨t,trace⟩
    obtain ⟨j,u,first,last⟩ := Runs.bind_iff.mp (Flow.VM.execution_iff.mp trace)
    have hit := result_iff.mp first
    exact ⟨j,u,hit,((goals_iff (array_origin hit)).mp last).1⟩
  rintro ⟨j,t,hit,checks⟩
  exact ⟨t,Flow.VM.execution_iff.mpr (.bind (result_iff.mpr hit)
    ((goals_iff (array_origin hit)).mpr ⟨checks,rfl⟩))⟩

end JsProof.Test262.RegExpUnicodeMatch.MatcherFlow
