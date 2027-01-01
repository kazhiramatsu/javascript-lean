import FlowClassErrorFrame

/-! Reify an implicit TypeError only when caught. Explicit throws
    retain identity. The constructor and identity checks run in the
    heap after catch, including any new error object. -/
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

def errorObject (ctor : Objects.ObjectId) : Code V :=
  .read fun h =>
  fetch (ObjectBox.read h ctor (key "prototype")) fun
    | .object proto =>
      (make {prototype := some proto}).bind fun id => .done (.object id)
    | _ => .blocked "invalid error prototype"

theorem error_effect (ctor h) : effect (errorObject ctor) h = fresh h ctor := by
  unfold errorObject fresh
  rw [effect]
  cases ObjectBox.read h ctor (key "prototype") with
  | none => rfl
  | some v => cases v <;> rfl

def caught : Answer → Code V
  | .normal _ => .blocked "expected an exception"
  | .throwValue e => .done e
  | .typeError => errorObject typeCtor

theorem caught_effect (status h) :
    effect (caught status) h = catchError h status := by
  cases status
  · rfl
  · exact error_effect ..
  · rfl

def compare (wanted : Expected) (err : V) (thrown : Option V) : Code Unit :=
  .read fun h => insist (wanted.agrees h err thrown) (.done ())

theorem compare_effect (wanted err thrown h) :
    effect (compare wanted err thrown) h =
      ((guard (wanted.agrees h err thrown) : Option Unit) >>= fun _ => some ((),h)) := by
  rw [compare,effect,test]
  rfl

def handle (wanted : Expected) (thrown : Option V) (status : Answer) : Code Unit :=
  (caught status).bind fun err => compare wanted err thrown

theorem handle_effect (wanted thrown status h) :
    effect (handle wanted thrown status) h =
      ((do
        let (err,t) ← catchError h status
        guard (wanted.agrees t err thrown)
        return t) : Option World).map (fun t => ((),t)) := by
  rw [handle,sequence,caught_effect]
  cases catchError h status with
  | none => rfl
  | some pair =>
    rcases pair with ⟨err,t⟩
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [compare_effect]
    cases wanted.agrees t err thrown <;> rfl

end JsProof.Test262.SuperErrors.ErrorFlow
