import FlowClassExtendsBound
import FlowClassExtendsGetter
import FlowClassExtendsInvalid
import FlowClassExtendsSequence

/-! File-level equivalence retains the evaluation-specific realm
    and the complete final world of the original source judgments. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Test262.ClassExtends.ExtendsFlow
open Objects
open GeneratorMeta (V key str num flag)
open ObjectBox (World State put)
open AssignmentProperty (Layout declare)
open CompoundAccess (plain)
open SuperMethod.MethodFlow (Code noCalls no_calls make)
open Flow.Linear (emit effect machine effect_of_implements fetch insist lookup test)
open ObjectBox (Brand)
open Objects.ClassDefinition (Parent Heritage method)
open Flow.ClassHeritage (choose Reads)
open ClassBuild.BuildFlow (generated generated_effect generated_shape)
open SuperMethod.MethodFlow (Dispatcher)
open Flow.OrdinaryAccess (Dispatches)
open Flow.ClassHeritage (choose_iff)
open Flow.Linear renaming sequence → seq_effect

def realm : Program → World
  | .getter g => g.startHeap
  | .invalid _ => mathRealm
  | .sequence start _ _ => (initial start).heap
  | _ => SuperErrors.initial

def compile : Program → Code Unit
  | .attempts rs => trials rs
  | .getter g => getter g
  | .bound => fromBound
  | .invalid p => invalid p
  | .sequence _ want label => sequencePlan want label

theorem compiled (strict p) :
    effect (compile p) (realm p) = (p.run strict).map fun t => ((),t) := by
  cases p with
  | attempts rs => exact trials_effect rs _
  | getter g => exact getter_effects g
  | bound => exact bound_effect
  | invalid p => exact invalid_effect p
  | sequence start want label => exact sequence_effect start want label

def Executed (p : Program) (t : World) : Prop :=
  Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (compile p) (realm p))
    (Flow.VM.start (.done ()) t)

theorem executed_iff {strict p t} :
    Executed p t ↔ Passed strict p t := by
  rw [Executed,Flow.Linear.trace_iff,compiled strict,← run_iff]
  cases p.run strict with
  | none => exact ⟨(fun no => nomatch no),(fun no => nomatch no)⟩
  | some u => constructor <;> intro eq <;> cases eq <;> rfl

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p t, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Executed p t

theorem pass_iff {strict effective} :
    Pass strict effective ↔ ClassExtends.Pass strict effective := by
  constructor
  · rintro ⟨ts,p,t,l,r,h⟩
    exact ⟨ts,p,t,l,r,executed_iff.mp h⟩
  · rintro ⟨ts,p,t,l,r,h⟩
    exact ⟨ts,p,t,l,r,executed_iff.mpr h⟩

end JsProof.Test262.ClassExtends.ExtendsFlow
