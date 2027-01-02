import FlowClassStringTrimAccess

/-! Only a successful text completion can be trimmed. The guard checks representability on the untrimmed result before the two-sided strip and assertion. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringTrimTypes.TypesFlow
open Objects
open Values (Text)
open Flow (Runs)
open Flow.Linear (machine effect sequence insist insisting expectTrue Confirms)
open StringScripts (World State getter)
open StringScripts.StringFlow (Code V OutcomeCode allocate fire fires)
open StringTrim.TrimFlow (borrow borrow_iff loan_iff First first_trim dispatch_iff)
open PrimitiveHome (key)

open Objects.Strings (allowed allowed_iff)
open Objects.Strings.Trimming (strip)

def value (source : Source) (i : ObjectId) : Code Text :=
  (invokeFirst source i).bind fun
  | .normal (.primitive (.text s)) => insist (allowed s) (.done s)
  | _ => .blocked "first method did not return text"

theorem value_iff {source : Source} {i h s t} :
    Runs machine (value source i) h s t ↔
      StringTrim.dispatch (ops source i) h i source.method = some (s,t) := by
  rw [value,Runs.bind_iff,dispatch_iff]
  constructor
  · rintro ⟨out,u,ran,step⟩
    cases out with
    | normal v =>
      cases v with
      | primitive x =>
        cases x <;> try cases step
        obtain ⟨valid,done⟩ := insisting.mp step
        cases done
        exact ⟨access_iff.mp ran,allowed_iff.mp valid⟩
      | _ => cases step
    | _ => cases step
  rintro ⟨first,valid⟩
  exact ⟨_,_,access_iff.mpr first,insisting.mpr ⟨allowed_iff.mpr valid,.done⟩⟩

def inspect (p : Program) (i : ObjectId) : Code Unit :=
  borrow.bind fun _ =>
  (value p.source i).bind fun s =>
    expectTrue (Harness.same (.text (strip .both s)) (.text p.expected))

theorem inspect_iff {p i h t} : Runs machine (inspect p i) h () t ↔ Observed p i h t := by
  rw [inspect,Runs.bind_iff]
  constructor
  · rintro ⟨_,u,took,rest⟩
    obtain ⟨s,v,made,seen⟩ := Runs.bind_iff.mp rest
    obtain ⟨ok,rfl⟩ := (Confirms.test ..).run.mp seen
    obtain ⟨first,valid⟩ := dispatch_iff.mp (value_iff.mp made)
    obtain ⟨a,b,mask,hit,called⟩ := first_iff.mp first
    exact ⟨u,s,a,b,borrow_iff.mp took,mask,hit,called,(first_trim first).mpr ⟨valid,ok⟩⟩
  rintro ⟨u,s,a,b,took,mask,hit,called,cut⟩
  have first := first_iff.mpr ⟨a,b,mask,hit,called⟩
  obtain ⟨valid,same⟩ := (first_trim first).mp cut
  exact ⟨(),u,borrow_iff.mpr took,.bind (value_iff.mpr (dispatch_iff.mpr ⟨first,valid⟩))
    ((Confirms.test ..).run.mpr ⟨same,rfl⟩)⟩

end JsProof.Test262.StringTrimTypes.TypesFlow
