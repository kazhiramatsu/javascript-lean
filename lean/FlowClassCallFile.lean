import FlowClassCallHandle
import FlowClassCallForward
import FlowClassCallForeign
import Test262SuperCalls

/-! Uniform source-to-trace result for the main and foreign-realm
    super-call profiles. Each constructor is a composed Flow program
    with the same target, argument values, receiver and final heap. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Test262.SuperCalls.CallFlow
open Objects (ObjectId)
open GeneratorMeta (V key str num flag)
open ObjectBox (World State put)
open AssignmentProperty (Layout declare)
open SuperErrors (Expected)
open SuperMethod.MethodFlow (Code noCalls no_calls layout make)
open Flow.Linear (emit effect machine effect_of_implements sequence fetch insist lookup test)

def compile (_strict : Bool) : Program → Code Unit
  | .failed f want => failure f want
  | .replace what => observe what
  | .forward f => forward f
  | .otherRealm expected => realmCheck expected

theorem compiled (strict p) :
    effect (compile strict p) SuperErrors.initial =
      (p.run strict).map (fun t => ((),t)) := by
  cases p with
  | failed f want => exact failure_effect f want
  | replace what => exact observe_effect what
  | forward f => exact forward_effect f
  | otherRealm expected => exact realm_check expected

def Execution (strict : Bool) (p : Program) (h : World) :=
  Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (compile strict p) SuperErrors.initial)
    (Flow.VM.start (.done ()) h)

theorem execution_iff {strict p h} :
    Execution strict p h ↔ Passed strict p h := by
  rw [Execution,Flow.Linear.trace_iff,compiled,← run_iff]
  cases p.run strict with
  | none => exact ⟨(by intro no; cases no),(by intro no; cases no)⟩
  | some t =>
    constructor <;> intro eq <;> cases eq <;> rfl

theorem unique {strict p h t} (a : Execution strict p h) (b : Execution strict p t) :
    h = t := (execution_iff.mp a).unique (execution_iff.mp b)

theorem checked_iff {strict : Bool} {p : Program} :
    p.check strict = true ↔ ∃ h, Execution strict p h := by
  rw [check_iff]
  exact ⟨fun ⟨_,ok⟩ => ⟨_,execution_iff.mpr ok⟩,fun ⟨_,ok⟩ => ⟨_,execution_iff.mp ok⟩⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p h, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Execution strict p h

theorem pass_iff {strict effective} : Pass strict effective ↔ SuperCalls.Pass strict effective := by
  constructor
  · rintro ⟨_,_,_,tokens,parsed,trace⟩
    exact ⟨_,_,_,tokens,parsed,execution_iff.mp trace⟩
  · rintro ⟨_,_,_,tokens,parsed,passed⟩
    exact ⟨_,_,_,tokens,parsed,execution_iff.mpr passed⟩

end JsProof.Test262.SuperCalls.CallFlow
