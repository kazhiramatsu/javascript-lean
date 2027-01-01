import FlowClassScheduleAction
import FlowClassScheduleError

/-! File-level equivalence for plain and property-helper class schedules.
    The machine proof for the ordinary branch also retains all saved
    class definitions before projecting the final heap. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Test262.ClassSchedule.ScheduleFlow
open Objects
open GeneratorMeta (V key str num flag)
open ObjectBox (World State put)
open AssignmentProperty (Layout declare)
open CompoundAccess (plain)
open SuperMethod.MethodFlow (Code noCalls no_calls make)
open Flow.Linear (emit effect machine effect_of_implements sequence fetch insist lookup test)
open ObjectBox (Brand)
open Objects.ClassDefinition (Parent Heritage method)
open Objects.ClassDefinition (Field Pending Captured Filled Interrupted)
open Flow.Linear.Commands (receipt)
open Flow.Linear (isolate isolate_eq)

def realm : Program → World
  | .ordinary _ => initial.heap
  | .abrupt r => r.initial
  | .name b _ _ => start b

def compile : Program → Code Unit
  | .ordinary xs => .read fun h =>
    (isolate {initial with heap := h} (series xs)).bind fun r =>
      .write r.2.heap (.done ())
  | .abrupt r => failedInit r
  | .name _ left right => (failedKey left).bind fun _ => failedKey right

theorem compiled (strict p) :
    effect (compile p) (realm p) = (p.run strict).map receipt := by
  cases p with
  | ordinary xs =>
    rw [compile,realm,effect,sequence,isolate_eq,series_effect,Program.run]
    change (Option.map _ (Option.map _ (execute initial xs)) >>= _) = _
    cases execute initial xs <;> rfl
  | abrupt r => exact failed_init r
  | name b left right =>
    rw [compile,realm,sequence,failed_key,Program.run]
    cases left.run (start b) with
    | none => rfl
    | some u => exact failed_key right u

def Executed (p : Program) (t : World) : Prop :=
  Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (compile p) (realm p))
    (Flow.VM.start (.done ()) t)

theorem executed_iff {strict p t} :
    Executed p t ↔ Passed strict p t :=
  (Flow.Linear.Commands.trace (compiled strict p)).trans run_iff

def Pass (helpers strict : Bool) (effective : String) : Prop :=
  ∃ ts p t, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧
    p.helper = helpers ∧ Executed p t

theorem pass_iff {helpers strict effective} :
    Pass helpers strict effective ↔ ClassSchedule.Pass helpers strict effective := by
  constructor
  · rintro ⟨ts,p,t,l,r,kind,h⟩
    exact ⟨ts,p,t,l,r,kind,executed_iff.mp h⟩
  · rintro ⟨ts,p,t,l,r,kind,h⟩
    exact ⟨ts,p,t,l,r,kind,executed_iff.mpr h⟩

theorem ordinary_iff {xs t} :
    Executed (.ordinary xs) t ↔
      ∃ m, Flow.Runs machine (series xs) initial () m ∧ m.heap = t := by
  rw [executed_iff (strict := false),Passed]
  constructor
  · rintro ⟨m,ran,rfl⟩
    exact ⟨m,series_iff.mpr ran,rfl⟩
  · rintro ⟨m,ran,rfl⟩
    exact ⟨m,series_iff.mp ran,rfl⟩

end JsProof.Test262.ClassSchedule.ScheduleFlow
