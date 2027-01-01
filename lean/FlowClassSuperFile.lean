import FlowClassSuperItemsFile
import FlowClassSuperRecordFile

/-! One source interface for all SuperScripts profiles. The original
    parser and the helper choice are preserved. A statement of the
    other form can never produce an execution witness. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.SuperScripts.SuperFlow

def Execution : Profile → Statement → Prop
  | .items,.items env slots goal => ItemsFlow.Execution env slots goal
  | .record p,.record env es body bump expected =>
    RecordFlow.Execution p env es body bump expected
  | _,_ => False

theorem execution_iff {profile stmt} : Execution profile stmt ↔ Successful profile stmt := by
  cases profile <;> cases stmt
  · exact ItemsFlow.execution_iff
  · rfl
  · rfl
  · exact RecordFlow.execution_iff

def Complete (profile : Profile) (ss : List Statement) : Prop :=
  ∃ stmt, ss = [stmt] ∧ Execution profile stmt

theorem complete_iff {profile ss} : Complete profile ss ↔ Completes profile ss := by
  constructor
  · rintro ⟨stmt,rfl,ran⟩
    exact execution_iff.mp ran
  · intro ok
    match ss with
    | [stmt] => exact ⟨stmt,rfl,execution_iff.mpr ok⟩
    | [] | _::_::_ => cases ok

theorem checked_iff {profile ss} : check profile ss = true ↔ Complete profile ss :=
  (completes_iff ..).trans complete_iff.symm

def Pass (profile : Profile) (strict : Bool) (src : String) :=
  ∃ ts ss, LexedWith (lexAll profile) strict src ts ∧ parse profile ts = some ss ∧
    ss ≠ [] ∧ Complete profile ss

theorem pass_iff {profile strict src} :
    Pass profile strict src ↔ SuperScripts.Pass profile strict src := by
  constructor
  · rintro ⟨_,_,lexed,parsed,some,ran⟩
    exact ⟨_,_,lexed,parsed,some,complete_iff.mp ran⟩
  · rintro ⟨_,_,lexed,parsed,some,ok⟩
    exact ⟨_,_,lexed,parsed,some,complete_iff.mpr ok⟩

theorem pass_items {strict src} :
    Pass .items strict src ↔ ItemsFlow.Pass strict src :=
  pass_iff.trans ItemsFlow.pass_iff.symm

theorem pass_record {profile strict src} :
    Pass (.record profile) strict src ↔ RecordFlow.Pass profile strict src :=
  pass_iff.trans RecordFlow.pass_iff.symm

theorem parsed {profile strict src ts ss}
    (tokens : LexedWith (lexAll profile) strict src ts)
    (declarations : parse profile ts = some ss)
    (ok : check profile ss = true) : Pass profile strict src := by
  obtain ⟨stmt,rfl,ran⟩ := checked_iff.mp ok
  exact ⟨_,_,tokens,declarations,(by intro no; cases no),stmt,rfl,ran⟩

end JsProof.Test262.SuperScripts.SuperFlow
