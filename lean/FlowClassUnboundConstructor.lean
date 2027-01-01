import FlowClassMethodEntry
import FlowClassBoxFunctions
import FlowClassConstructorCall
import Test262SuperUnbound

/-! Build the two classes and error constructor, then expose the base
    constructor as a subprogram. The base allocates its instance before
    raising the harness exception, without installing a this binding. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Test262.SuperUnbound.UnboundFlow
open Values (Text)
open Objects
open GeneratorMeta (V key num)
open ObjectBox (World State)
open CompoundAccess (plain constant)
open SuperMethod.MethodFlow (Code Answer make layout noCalls no_calls)
open DeleteRedirect (derived start reference normal operations errorId Constructed)
open Flow.Linear (emit effect machine effect_of_implements sequence fetch insist lookup test onBlocked)
open Flow.Effect (Implements)

def startUp : Code Unit :=
  (ObjectBox.BoxFlow.function .undef).bind fun err =>
  .read fun h =>
  .write (ObjectBox.put h "Test262Error" err) <|
    (layout none).bind fun parent =>
    (layout (some parent)).bind fun _ => .done ()

theorem starts :
    effect startUp CompoundEnv.initial = some ((),start) := by
  rw [startUp,sequence,ObjectBox.BoxFlow.function_effect]
  rfl

def exception (msg : Text) : Code V :=
  (ObjectBox.BoxFlow.raise .harness).bind fun
    | .throwValue (.object i) =>
      .read fun u =>
      fetch (u.node i) fun o =>
      .write (u.setNode i (o.put (key "message") (.fresh (.primitive (.text msg)))))
        (.done (.object i))
    | _ => .blocked "expected an allocated Test262Error"

theorem exception_effect (msg h) :
    effect (exception msg) h = DeleteRedirect.exception msg h := by
  rw [exception,sequence,ObjectBox.BoxFlow.raise_effect,DeleteRedirect.exception]
  cases CompoundAccess.raiseError .harness h with
  | none => rfl
  | some pair =>
    rcases pair with ⟨v,u⟩
    cases v with
    | normal | typeError => rfl
    | throwValue e =>
      cases e with
      | primitive | symbol => rfl
      | object i =>
        dsimp only [Option.bind_eq_bind,Option.bind_some]
        rw [effect]
        cases u.node i <;> rfl

abbrev Reply := Except (Option V) ObjectId

def raise (msg : Text) : Code Reply :=
  onBlocked ((exception msg).bind fun err => .done (.error (some err))) (.done (.error none))

theorem raise_effect (msg h) :
    effect (raise msg) h = some (match DeleteRedirect.exception msg h with
      | none => (.error none,h)
      | some (e,t) => (.error (some e),t)) := by
  rw [raise,onBlocked,effect,Flow.Linear.resume_effect,sequence,exception_effect]
  cases DeleteRedirect.exception msg h <;> rfl

def create (msg : Text) (_ : ObjectId) (_ : Unit) (target : ObjectId) : Code Reply :=
  onBlocked ((ObjectBox.BoxFlow.load target (key "prototype")).bind fun
    | .object proto => (make {prototype := some proto}).bind fun _ => raise msg
    | _ => .done (.error none)) (.done (.error none))

theorem create_effect (msg fn values target h) :
    effect (create msg fn values target) h =
      some ((operations msg).construct h fn values target) := by
  rw [create,onBlocked,effect,Flow.Linear.resume_effect,sequence,ObjectBox.BoxFlow.load_effect]
  unfold operations DeleteRedirect.parent Delete.operations
  dsimp only
  cases ObjectBox.read h target (key "prototype") with
  | none => rfl
  | some v =>
    cases v with
    | primitive | symbol => rfl
    | object proto =>
      dsimp only [Option.bind_eq_bind,Option.map_some,Option.bind_some]
      rw [sequence,show effect (make {prototype := some proto}) h =
        some (h.allocate {prototype := some proto}) from rfl]
      dsimp only [Option.bind_eq_bind,Option.bind_some]
      rw [raise_effect]
      cases DeleteRedirect.exception msg (h.allocate {prototype := some proto}).2 <;> rfl

end JsProof.Test262.SuperUnbound.UnboundFlow
