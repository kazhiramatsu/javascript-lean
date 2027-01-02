import JModelIteratorThrownSteps
import JModelIteratorLazyDrive
import JModelIteratorConsumerBoundary

/-!
An inner exception triggers the outer return method. Retain the original thrown value and publish the write and the fresh result allocation in that order.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.IteratorThrown
open Test262 Objects
open AsyncMachine (Ends relation)
open Flow.Linear (Code effect sequence continue_eq fetch insist)
open IteratorTrace (Memory Cell root Response)
open GeneratorMeta (V key guarded)
open IteratorClosure (closedKey on userReturn)
open IteratorInnerThrow (Layout Site hooks context helper)
open Keyed.Constructor (nextKey doneKey valueKey)
variable {i j c fn : ObjectId} {h u t z : Memory}
  {p : IteratorInnerThrow.Program} {l : Layout} {fixed : Bool}
  {v : V} {field : IteratorClosure.Field} {call : Calls Cell} {flag : Bool}
open Flow.Linear (onBlocked resume_effect)
open IteratorReplacement (Task invalid)
open IteratorObserved (put)
open IteratorLaziness (step drive drive_iff step_iff)
open IteratorConsumerVM (allocate_iff)
open Assignment.Closing (returnKey)
open Iteration.Helper (Cursor)

def result : Objects.Object :=
  {prototype := some root,properties := [(doneKey,.fresh (on true))]}

def finish (i : ObjectId) (field : IteratorClosure.Field) : Task :=
  onBlocked ((put i closedKey (on field.write)).bind fun _ => returning result) invalid

theorem finish_eq (i : ObjectId) (f : IteratorClosure.Field) (h : Memory) :
    effect (finish i f) h = some (IteratorLazy.finish h i f) := by
  rw [finish,onBlocked,effect,resume_effect,sequence,put,sequence,
    IteratorProperty.assign_eq,IteratorLazy.finish,IteratorClosure.finish,IteratorClosure.write]
  cases Objects.set IteratorTrace.call h i closedKey (on f.write) (.object i) h.nodes.length with
  | none => rfl
  | some pair =>
    obtain ⟨tag,t⟩ := pair
    cases tag with
    | normal b => cases b <;> rfl
    | _ => rfl

theorem finished :
    Ends (finish i field) h (.normal (.object j)) t ↔
      IteratorLazy.finish h i field = (.normal (.object j),t) := by
  rw [relation,Flow.Linear.runs_iff,finish_eq,Option.some.injEq]

theorem after_failure {r : Iteration.Record} {stage : Spread.Access}
    (cursor : Cursor)
    (failed : Ends (step (hooks l p) true r) h (.failed stage (.thrown v)) t)
    (got : Ends (IteratorProperty.load (hooks l p).call l.outer returnKey) t (.normal (.object userReturn)) z)
    (called : Ends (finish l.outer p.field) z (.normal (.object i)) u) :
    Ends (drive (helper l p) 1 ⟨cursor,some r⟩) h (cursor,.throwValue v) u ∧
      ∃ mid, Ends (put l.outer closedKey (on p.field.write)) z () mid ∧
        Ends (FromClient.allocate result) mid i u := by
  obtain ⟨reaches,mid,wrote,allocated⟩ := IteratorInnerThrow.close_after_failure cursor
    (step_iff.mp failed) (IteratorProperty.loaded.mp got) (finished.mp called)
  exact ⟨drive_iff.mpr ⟨1,Nat.le_refl _,reaches⟩,mid,IteratorObserved.put_iff.mpr wrote,
    allocate_iff.mpr (by cases allocated; rfl)⟩

end JsProof.JSCert.Registered.IteratorThrown
