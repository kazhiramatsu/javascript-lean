import FlowClassErrorStages
import FlowClassErrorCatch
import Test262SuperErrors

/-! Preparation allocates the thrown object and callback before the
    method frame and receiver are installed. The handler sees the
    actual result of the failing operation. -/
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

def ready (host : Host) (empty strict : Bool)
    (expr : Scope → Objects.Compound.Property.Expression State)
    (ops : Objects.Conversion.Operations State) (thrown : Option V) : Code Plan :=
  (enter host empty strict).bind fun s =>
    .read fun t => .done ⟨s,t,expr s,ops,thrown⟩

def setup (host : Host) (strict : Bool) : Fault → Code Plan
  | .nullBase name => ready host true strict (fun _ => name.index) Compound.conversion none
  | .absent =>
    ready host false strict (fun s => AssignmentVariable.read s.strict "test262unresolvable")
      Compound.conversion none
  | .direct =>
    (errorObject testCtor).bind fun err =>
    (emit (fun h => ObjectBox.generated h .undef)).bind fun fn =>
    ready host false strict (fun _ => thrower fn err) Compound.conversion (some err)
  | .conversion =>
    (errorObject testCtor).bind fun err =>
    (emit (fun h => ObjectBox.generated h .undef)).bind fun fn =>
    (emit (fun t => ObjectBox.literalObject t [(key "toString",fn)])).bind fun obj =>
    ready host false strict (fun _ => constant obj) (operations fn obj err) (some err)

theorem setup_effect (host strict fault) :
    effect (setup host strict fault) initial =
      (prepare host strict fault).map fun p => (p,p.heap) := by
  cases fault with
  | nullBase name =>
    rw [setup,prepare,ready,sequence,enter_effect]
    cases frame host true strict initial with
    | none => rfl
    | some pair => cases pair; rfl
  | absent =>
    rw [setup,prepare,ready,sequence,enter_effect]
    cases frame host false strict initial with
    | none => rfl
    | some pair => cases pair; rfl
  | direct =>
    rw [setup,prepare,sequence,error_effect]
    cases fresh initial testCtor with
    | none => rfl
    | some pair =>
      rcases pair with ⟨err,h⟩
      dsimp only [Option.bind_eq_bind,Option.bind_some]
      rw [sequence,Flow.Linear.emit_effect]
      dsimp only [Option.bind_eq_bind,Option.bind_some]
      rw [ready,sequence,enter_effect]
      cases frame host false strict (ObjectBox.generated h .undef).2 with
      | none => rfl
      | some pair => cases pair; rfl
  | conversion =>
    rw [setup,prepare,sequence,error_effect]
    cases fresh initial testCtor with
    | none => rfl
    | some pair =>
      rcases pair with ⟨err,h⟩
      dsimp only [Option.bind_eq_bind,Option.bind_some]
      rw [sequence,Flow.Linear.emit_effect]
      dsimp only [Option.bind_eq_bind,Option.bind_some]
      rw [sequence,Flow.Linear.emit_effect]
      dsimp only [Option.bind_eq_bind,Option.bind_some]
      rw [ready,sequence,enter_effect]
      let gen := ObjectBox.generated h .undef
      cases frame host false strict (ObjectBox.literalObject gen.2 [(key "toString",gen.1)]).2 with
      | none => rfl
      | some pair => cases pair; rfl

def checkAccess (strict : Bool) (host : Host) (fault : Fault) (wanted : Expected) : Code Unit :=
  (setup host strict fault).bind fun p =>
    (reject p fault).bind (handle wanted p.thrown)

theorem access_effect (strict host fault wanted) :
    effect (checkAccess strict host fault wanted) initial =
      (access strict host fault wanted).map fun t => ((),t) := by
  unfold checkAccess access
  rw [sequence,setup_effect]
  cases prepare host strict fault with
  | none => rfl
  | some p =>
    dsimp only [Option.map,Option.bind_eq_bind,Option.bind_some]
    rw [sequence,failure_effect]
    cases failure p fault with
    | none => rfl
    | some result =>
      rcases result with ⟨status,t⟩
      exact handle_effect wanted p.thrown status t

end JsProof.Test262.SuperErrors.ErrorFlow
