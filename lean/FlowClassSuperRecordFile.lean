import FlowClassSuperRecord
import Test262Super

/-! Retain the identities and all three intermediate heaps, for every
    allocation choice. Each complete invocation must end with the heap
    left by the corresponding argument and parent subprograms. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.SuperScripts.RecordFlow
open CopyScripts (Realm Entry Setup Test)
open Flow.Linear (Cell effect sequence machine runs_iff)
open Flow.Constructor (Command Models Parent)
open Objects (ObjectId)

variable {es : List Entry} {body : List Test} {bump : Nat}
open CopyScripts.CopyFlow (prepare prepare_iff builds inspected)
variable {env : List Setup} {expected : Nat} {profile : CopyScripts.Profile}

def Trace {A : Type} (plan : CopyScripts.CopyFlow.Command A) (h : Realm) (a : A) (t : Realm) :=
  Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start plan h) (Flow.VM.start (.done a) t)

def Execution (profile : CopyScripts.Profile) (env : List Setup) (es : List Entry)
    (body : List Test) (bump expected : Nat) : Prop :=
  CopyScripts.helpers profile body = true ∧ 0+bump = expected ∧
    ∃ h i t after, Trace (prepare env) CopyScripts.initial () h ∧
      Trace (CopyScripts.CopyFlow.literal es) h i t ∧
      Trace (CopyScripts.CopyFlow.inspect i body) t () after ∧
      ∀ n, Invocation h es body bump n (SuperCall.returned ⟨after,expected⟩ n)

theorem execution_iff : Execution profile env es body bump expected ↔
    RecordPass profile env es body bump expected := by
  constructor
  · rintro ⟨used,count,_,_,_,_,started,made,seen,applied⟩
    exact ⟨used,count,_,_,_,_,prepare_iff.mp (Flow.VM.execution_iff.mp started),
      builds.mp (Flow.VM.execution_iff.mp made),inspected.mp (Flow.VM.execution_iff.mp seen),
      fun n => invocation_iff.mp (applied n)⟩
  · rintro ⟨used,count,_,_,_,_,started,made,seen,applied⟩
    exact ⟨used,count,_,_,_,_,Flow.VM.execution_iff.mpr (prepare_iff.mpr started),
      Flow.VM.execution_iff.mpr (builds.mpr made),Flow.VM.execution_iff.mpr (inspected.mpr seen),
      fun n => invocation_iff.mpr (applied n)⟩

theorem checked_iff :
    (CopyScripts.Statement.mk env .construct es body bump expected).check profile = true ↔
    Execution profile env es body bump expected :=
  (record_iff ..).trans execution_iff.symm

def Pass (profile : CopyScripts.Profile) (strict : Bool) (src : String) :=
  ∃ ts env es body bump expected,
    LexedWith (lexAll (.record profile)) strict src ts ∧
    parse (.record profile) ts = some [.record env es body bump expected] ∧
    Execution profile env es body bump expected

theorem pass_iff {strict src} :
    Pass profile strict src ↔ SuperScripts.Pass (.record profile) strict src := by
  constructor
  · rintro ⟨_,env,es,body,bump,expected,lexed,parsed,ran⟩
    exact ⟨_,_,lexed,parsed,(by intro h;cases h),execution_iff.mp ran⟩
  · rintro ⟨_,ss,lexed,parsed,_,ok⟩
    match ss with
    | [.record env es body bump expected] =>
      exact ⟨_,env,es,body,bump,expected,lexed,parsed,execution_iff.mpr ok⟩
    | [.items ..] | [] | _::_::_ => cases ok

end JsProof.Test262.SuperScripts.RecordFlow
