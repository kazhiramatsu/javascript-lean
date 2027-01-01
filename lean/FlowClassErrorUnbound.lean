import FlowClassErrorCatch
import Test262SuperErrorsUnbound

/-! The inner catch records the first ReferenceError. Falling through
    the derived constructor still has to resolve this and therefore
    allocates a second ReferenceError. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Test262.SuperErrors.ErrorFlow
open GeneratorMeta (V key str num)
open ObjectBox (World State put)
open CompoundAccess (plain constant)
open Flow.Linear (emit effect machine effect_of_implements sequence fetch insist lookup test)
open Flow.Effect (Implements)
open SuperMethod (Host Name Scope)
open SuperMethod.MethodFlow (Code Answer noCalls no_calls installMethod install_effect
  entry entry_effect layout make)

def current : Code Answer :=
  .read fun h =>
    match ObjectBox.lookup h Delete.thisName with
    | some v => .done (.normal v)
    | none =>
      let error := CompoundEnv.referenceError h
      .write error.2 (.done (.throwValue error.1))

theorem current_iff : Implements machine current Delete.current := by
  intro h out t
  rw [Flow.Linear.runs_iff,current,effect,Delete.current]
  cases ObjectBox.lookup h Delete.thisName <;> rfl

def first (name : Name) : Code Answer :=
  (layout (some Delete.objectLayout)).bind fun cls =>
    Flow.OrdinaryReference.evaluate plain noCalls cls.prototype current
      (.done (.normal (.primitive (.text name.text))))

theorem first_effect (n : Name) :
    effect (first n) initial = evaluateThis n := by
  rw [first,sequence]
  change effect (Flow.OrdinaryReference.evaluate _ _ child.1.prototype _ _) child.2 = _
  exact effect_of_implements (Flow.OrdinaryReference.evaluate_iff _ no_calls
    current_iff (Flow.Effect.Implements.done _)) _

def finish : Code Answer :=
  .read fun h =>
    let binding := match ObjectBox.lookup h Delete.thisName with
      | none => some none
      | some (.object id) => some (some id)
      | _ => none
    fetch binding fun value =>
      match Classes.Derived.finish value .normal with
      | .object id => .done (.normal (.object id))
      | .exception .uninitialized =>
        let err := CompoundEnv.referenceError h
        .write err.2 (.done (.throwValue err.1))
      | _ => .blocked "unexpected constructor completion"

theorem finish_effect (h) : effect finish h = finishDerived h := by
  rw [finish,effect,finishDerived]
  cases ObjectBox.lookup h Delete.thisName with
  | none => rfl
  | some v => cases v <;> rfl

def outer (wanted : Expected) : Code Unit :=
  finish.bind fun
    | .throwValue _ => .read fun h =>
      fetch (ObjectBox.lookup h "caught") fun err => compare wanted err none
    | _ => .blocked "constructor returned"

def inner (name : Name) (wanted : Expected) : Code Unit :=
  (first name).bind fun
    | .throwValue err => .read fun h => .write (put h "caught" err) (outer wanted)
    | _ => .blocked "expected uninitialized this"

theorem inner_effect (name wanted) :
    effect (inner name wanted) initial =
      (unbound name wanted).map (fun t => ((),t)) := by
  unfold inner unbound
  rw [sequence,first_effect]
  cases evaluateThis name with
  | none => rfl
  | some r =>
    rcases r with ⟨status,t⟩
    cases status with
    | throwValue err =>
      dsimp only [Option.bind_eq_bind,Option.bind_some]
      rw [effect,effect,outer,sequence,finish_effect]
      cases finishDerived (put t "caught" err) with
      | none => rfl
      | some r =>
        rcases r with ⟨last,w⟩
        cases last with
        | throwValue _ =>
          dsimp only [Option.bind_eq_bind,Option.bind_some]
          rw [effect]
          cases ObjectBox.lookup w "caught" with
          | none => rfl
          | some value =>
            dsimp only [fetch,Option.bind_eq_bind,Option.bind_some]
            rw [compare_effect]
            cases wanted.agrees w value none <;> rfl
        | _ => rfl
    | _ => rfl

end JsProof.Test262.SuperErrors.ErrorFlow
