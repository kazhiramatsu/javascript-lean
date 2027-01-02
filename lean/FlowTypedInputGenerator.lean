import FlowGeneratorControlPlan
import FlowTypedSequenceBatch
import Test262TypedInput

/-! The source iterator first yields 0. The resume argument is
next(undefined), and the throw allocates in the new entry heap. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedInputComposition
open TypedInput
open TypedStaticGate (State Event Memory iteratorKey errorObject)
open TypedStaticGate.Id (src)
open Objects.TypedArrays.Static (End)
open Objects.TypedArrays.ObjectInput (shared)
open Objects.TypedArrays (Element)
open TypedArrayFamily (Factory Features Visits)
open Flow.Linear (Code machine effect sequence fetch require require_iff)
open Flow (Runs)
open DataViewFlow (Trace)
open GeneratorMeta (V key num)
variable {p : TypedInput.Program} {s : Source} {e : Element} {h t : Memory}
  {out : End TypedStaticGate.State} {a : Attempt} {w : Write}
open GeneratorControlComposition (Segment Fits)
open TypedStaticGate (emit unsupported fresh)
open Objects.Keyed.Constructor (valueKey doneKey)
open GeneratorMeta (flag)
abbrev Body := GeneratorControl.Flow Unit
abbrev Receipt := GeneratorControl.Receipt Unit Memory

def world : Flow.Linear.Projection Memory Memory :=
  Flow.Linear.projection id (fun _ h => h) (fun _ _ => rfl)
    (fun _ => rfl) (fun _ _ _ => rfl)

def allocate (_ : Unit) : Code Memory V :=
  .read fun h =>
    let (id,t) := h.allocate errorObject
    .write {t with extra := {t.extra with error := some id}} (.done (.object id))

theorem fits : Fits makeError allocate := fun _ _ => rfl

theorem segment_iff {body : Body} {r : Receipt} :
    Segment world allocate body h r ↔ GeneratorControl.drive makeError body h = some r :=
  fits.segment.trans ⟨GeneratorControl.Trace.run,GeneratorControl.drive_sound⟩

def result (h : Memory) (r : Receipt) : Objects.Outcome TypedStaticGate.State V :=
  match r.outcome with
  | .suspended v _ =>
    fresh r.state ((TypedStaticGate.ordinary.put valueKey (.fresh v)).put doneKey (.fresh (flag false)))
  | .stopped (.thrown e) => (.throwValue e,r.state)
  | _ => unsupported h

theorem drive_result {body : Body} {r : Receipt}
    (ran : Segment world allocate body (emit h .advance) r) :
    drivePart body h = result h r := by
  rw [drivePart,segment_iff.mp ran]
  obtain ⟨answer,u,es⟩ := r
  cases answer with
  | suspended => rfl
  | stopped exit => cases exit <;> rfl

def Suspends : Prop :=
  ∀ h, ∃ k, Segment world allocate program h ⟨.suspended (num 0) k,h,[]⟩ ∧
    k again = stage ∧
    ∀ t : Memory, ∃ v u, Segment world allocate (k again) t ⟨.stopped (.thrown v),u,[((),v)]⟩ ∧
      u.extra.error = some t.nodes.length ∧ v = .object t.nodes.length ∧
      u.node t.nodes.length = some errorObject

theorem suspends : Suspends := by
  intro h
  obtain ⟨k,yielded,stageEq,second⟩ := generator h
  refine ⟨k,fits.segment.mpr yielded,stageEq,fun t => ?_⟩
  obtain ⟨v,u,ran,stored,error,kind⟩ := second t
  exact ⟨v,u,fits.segment.mpr ran,stored,error,kind⟩

end JsProof.Test262.TypedInputComposition
