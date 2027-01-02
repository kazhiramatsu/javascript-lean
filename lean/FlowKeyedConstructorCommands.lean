import FlowKeyedConstructorExercise

/-!
A single begin phase must finish before any constructor test can run.
All exercises share the scope it installs, and retain the effects of the
preceding exercise.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.KeyedConstructorComposition
open Values Objects Flow.Linear KeyedConstructor
open GeneratorMeta (V key repack unpack)
open KeyedTable (Brand Leaf)
open Keyed.Constructor (Context End)
open ObjectBox (World)
open KeyedGate (Trace)
open KeyedSet (Enough)
variable {s t : KeyedConstructor.State} {h u : World} {x : Exercise}
  {out : End Registers} {fuel : Nat} {cmd : Cmd} {scope : KeyedConstructor.Scope}
  {xs ys : List Cmd} {p : KeyedConstructor.Program} {strict helpers : Bool}


def beginPlan (plan : Setup) : Plan Unit :=
  .read fun s =>
  insist s.scope.isNone <|
    (isolate s.heap (setup plan)).bind fun (scope,t) =>
    .write {s with heap := t,scope := some scope} (.done ())

theorem begin_eq (plan : Setup) (s : KeyedConstructor.State) :
    store (beginPlan plan) s = run s (.begin plan) := by
  rw [beginPlan,store_read,store_test,run]
  apply continue_eq;intro _
  rw [store_bind,isolate_eq,setup_eq]
  cases build s.heap plan <;> rfl

theorem begin_iff {plan : Setup} : Trace (beginPlan plan) s () t ↔ Step s t (.begin plan) := by
  rw [Trace,store_trace,begin_eq]
  refine ⟨step_sound,?_⟩
  rintro ⟨ready,scope,u,made,rfl⟩
  have built := trace_iff.mp (setup_iff.mpr made)
  rw [setup_eq] at built
  exact repack (x := ()) (by rw [ready];rfl) (repack built rfl)

def command (fuel : Nat) : Cmd → Plan Unit
  | .begin plan => beginPlan plan
  | .test x => exercise fuel x

theorem command_eq (cmd : Cmd) (s : KeyedConstructor.State) :
    store (command 0 cmd) s = run s cmd := by
  cases cmd with
  | begin => exact begin_eq ..
  | test => exact exercise_eq ..

theorem command_sound (ran : Trace (command fuel cmd) s () t) : Step s t cmd := by
  cases cmd with
  | begin => exact begin_iff.mp ran
  | test => exact exercise_sound ran

theorem command_complete (ok : Step s t cmd) :
    Enough fun f => Trace (command f cmd) s () t := by
  cases cmd with
  | begin => exact Enough.pure (begin_iff.mpr ok)
  | test => exact exercise_complete ok

end JsProof.Test262.KeyedConstructorComposition
