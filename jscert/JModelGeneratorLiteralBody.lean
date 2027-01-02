import JModelGeneratorLiteralFrame

/-!
The body runs after parameter initialization. Execution of a generator
records suspension after allocating its iterator. An ordinary call runs
its body immediately and reports its own completion.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.LiteralPlan
open Test262 LiteralMethod Flow.Linear
open GeneratorMeta (key)
open Objects (ObjectId)

def setName (name : String) (v : V) : Task V :=
  emit fun h => (.undef,save h name v)

def writeThree : List V → Task V
  | [a,b,c] => (setName "arg1" a).bind fun _ =>
    (setName "arg2" b).bind fun _ => setName "arg3" c
  | _ => .blocked "expected three arguments"

def body (f : LiteralMethod.Frame) : Task V :=
  (emit fun h => ((),record h .body)).bind fun _ =>
  match f.code.body with
  | .capture => setName "thisValue" f.self
  | .constant v => .done v
  | .empty => .done .undef
  | .identity _ => fetch f.args.head? .done
  | .reference => .read fun h => fetch (read h "await") (setName "fromBody")
  | .assign => writeThree f.args

theorem body_eq (h : Store) (f : LiteralMethod.Frame) :
    effect (body f) h = LiteralMethod.execute h f := by
  rw [body,sequence,emit_effect,Option.bind_eq_bind,Option.bind_some,LiteralMethod.execute]
  cases f.code.body with
  | reference =>
    dsimp only
    rw [effect,Flow.Linear.lookup]
    cases read (record h .body) "await" <;> rfl
  | identity =>
    dsimp only
    cases f.args.head? <;> rfl
  | assign =>
    cases f.args with
    | nil => rfl
    | cons _ xs =>
      cases xs with
      | nil => rfl
      | cons _ xs =>
        cases xs with
        | nil => rfl
        | cons _ xs => cases xs <;> rfl
  | _ => rfl

def pause (f : LiteralMethod.Frame) : Task Response :=
  .read fun h => fetch (value h f.id (key "prototype")) fun
    | .object proto =>
      let (i,t) := h.allocate {prototype := some proto}
      .write t (emit fun u => (.suspended i f,record u .suspend))
    | _ => .blocked "expected generator prototype"

theorem pause_eq (h : Store) (f : LiteralMethod.Frame) :
    effect (pause f) h = LiteralMethod.suspend h f := by
  rw [pause,effect,Flow.Linear.lookup,LiteralMethod.suspend]
  cases value h f.id (key "prototype") with
  | none => rfl
  | some v => cases v <;> rfl

def dispatch (f : LiteralMethod.Frame) : Task Response :=
  match f.code.kind with
  | .generator => pause f
  | .ordinary | .setter | .getter => (body f).bind fun v => .done (.returned v)
  | _ => .blocked "asynchronous method"

def invoke (id : ObjectId) (recv : AsyncActivation.Receiver) (args : List V) : Task Response :=
  (frame id recv args).bind dispatch

theorem invoked (h : Store) (id : ObjectId) (recv : AsyncActivation.Receiver) (args : List V) :
    effect (invoke id recv args) h = LiteralMethod.invoke h id recv args := by
  rw [invoke,sequence,frame_eq,LiteralMethod.invoke]
  cases LiteralMethod.enter h id recv args with
  | none => rfl
  | some pair =>
    obtain ⟨f,u⟩ := pair
    dsimp only [Option.bind_eq_bind,Option.bind]
    rw [dispatch]
    cases f.code.kind with
    | generator => exact pause_eq _ _
    | ordinary | setter | getter =>
      dsimp only
      rw [sequence,body_eq]
      cases LiteralMethod.execute u f with
      | none => rfl
      | some pair => cases pair; rfl
    | _ => rfl

end JsProof.JSCert.Registered.LiteralPlan
