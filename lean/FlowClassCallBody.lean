import FlowClassConstructorCall
import FlowClassMethodEntry
import Test262SuperCallsRun

/-! The arguments can mutate the heap or throw before the constructor
    test. The parent body can return an unrelated object in place of
    the allocated receiver. Capturing the forwarded arguments and the
    new target writes three distinct bindings. -/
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

def save {A : Type} (name : String) (v : V) (next : Code A) : Code A :=
  .read fun h => .write (put h name v) next

theorem save_effect {A : Type} (name v) (k : Code A) (h) :
    effect (save name v k) h = effect k (put h name v) := rfl

def arguments : Arguments → Code (Except Why (List V))
  | .given vs => .done (.ok vs)
  | .mark => save "evaluatedArg" (flag true) (.done (.ok [flag true]))
  | .thrower fn err => .read fun h =>
    match SuperErrors.thrower fn err h with
    | some (.throwValue e,t) => .write t (.done (.error (.raised e)))
    | _ => .done (.error .unsupported)

theorem arguments_effect (args h) :
    effect (arguments args) h = some (Arguments.evaluate h args) := by
  cases args with
  | given _ | mark => rfl
  | thrower fn err =>
    rw [arguments,effect,Arguments.evaluate]
    cases SuperErrors.thrower fn err h with
    | none => rfl
    | some r => rcases r with ⟨_|_|_,_⟩ <;> rfl

def body (self : ObjectId) (vs : List V) (target : ObjectId) : Body → Code (Except Why ObjectId)
  | .empty => .done (.ok self)
  | .custom obj => .done (.ok obj)
  | .raise err => .done (.error (.raised err))
  | .capture =>
    (make (Objects.Arguments.visible ObjectBox.Brand.ordinary.prototype vs)).bind fun id =>
    save "thisValue" (.object self) <|
    save "args" (.object id) <|
    save "actualNewTarget" (.object target) (.done (.ok self))

theorem body_effect (self vs target code h) :
    effect (body self vs target code) h = some (Body.run h self vs target code) := by
  cases code <;> rfl

def create (p : Plan) (fn : ObjectId) (vs : List V) (target : ObjectId) :
    Code (Except Why ObjectId) :=
  if fn == p.parent then .read fun h =>
    match p.proto h target with
    | none => .done (.error .unsupported)
    | some proto =>
      (make {prototype := some proto}).bind fun self => body self vs target p.body
  else .done (.error .unsupported)

theorem create_effect (p fn vs target h) :
    effect (create p fn vs target) h = some (p.construct h fn vs target) := by
  unfold create Plan.construct
  cases fn == p.parent
  · rfl
  change effect (.read _) h = _
  rw [effect]
  cases p.proto h target with
  | none => rfl
  | some proto =>
    dsimp only
    rw [sequence,make,Flow.Linear.emit_effect]
    exact body_effect ..

def invoke (p : Plan) : Code (SuperCall.Exit Why ObjectId) :=
  Flow.Constructor.invoke p.ops (arguments p.args) (create p) p.target

theorem invoke_effect (p h) : effect (invoke p) h = some (p.run h) :=
  Flow.Constructor.invoke_effect (ops := p.ops) (arguments_effect p.args) (create_effect p) p.target h

theorem invoke_iff {p h status t} :
    Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (invoke p) h)
      (Flow.VM.start (.done status) t) ↔ p.Executes h (status,t) :=
  Flow.Constructor.invoke_iff (ops := p.ops) (arguments_effect p.args) (create_effect p)

end JsProof.Test262.SuperCalls.CallFlow
