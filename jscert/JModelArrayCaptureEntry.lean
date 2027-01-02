import JModelArraySpeciesCtor
import Test262SpeciesCapture

/-! Allocate this before arguments, log the actual supplied size,
then publish the frame in the outer bindings. The ordinary receiver
and the argument object remain distinct even when the body returns
an unrelated object. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.JSCert.Registered.SpeciesCaptureVM
open Objects Test262
open Flow (Runs)
open Flow.Linear (machine effect fetch sequence require require_iff)
open Test262.SpeciesCaptures (Realm V Entry slots Operation)
open Test262.SpeciesScripts.SpeciesFlow (Code ResultCode)
open Test262.SpeciesScripts (initial)
variable {p : SpeciesCaptures.Program} {plan : SpeciesCaptures.Plan}
  {h t u : Realm} {n fn self : Nat}

open Test262.SpeciesCaptures (enter record expose target)
open Test262.SpeciesScripts (put increase)
open Flow.Linear.Commands (receipt)
open Flow.Linear.Gate (found)
variable {body : SpeciesCaptures.Code}

def enterCall (fn proto n : Nat) : Code (ObjectId × ObjectId) :=
  .read fun h =>
    let (i,t) := h.allocate {prototype := some proto}
    .write (SpeciesScripts.note t fn (.object i) [SpeciesScripts.index n]) <|
      .read fun t =>
        let (args,v) := t.allocate (slots n)
        .write v (.done (i,args))

theorem entry_effect (fn proto n h) :
    effect (enterCall fn proto n) h =
      let frame := enter h fn proto n
      some ((frame.receiver,frame.args),frame.heap) := rfl

def increment (name : String) (amount : Nat) : Code Unit :=
  .read fun h => fetch (SpeciesScripts.lookup h name) fun
    | .primitive (.number x) => fetch (Arrays.asLength x) fun n =>
      require (n + amount ≤ 9007199254740991)
        (.write (put h name (SpeciesScripts.index (n + amount))) (.done ()))
    | _ => .blocked "expected a numeric counter"

theorem increment_effect (name amount h) :
    effect (increment name amount) h = (increase h name amount).map receipt := by
  rw [increment,effect,increase]
  apply found
  intro value
  cases value with
  | primitive d =>
    cases d with
    | number x =>
      apply found
      intro size
      rw [Flow.Linear.require_eq]
      cases (guard (size + amount ≤ 9007199254740991) : Option Unit) <;> rfl
    | _ => rfl
  | _ => rfl

def saveReceiver (body : SpeciesCaptures.Code) (i : Nat) : Code Unit :=
  match body.globals with
  | none => .done ()
  | some names =>
    (increment names.count names.amount).bind fun _ =>
      .read fun h => .write (put h names.receiver (.object i)) (.done ())

theorem receiver_effect (body i a h) :
    effect (saveReceiver body i) h = (expose body ⟨i,a,h⟩).map receipt := by
  rw [saveReceiver,expose]
  cases body.globals with
  | none => rfl
  | some g =>
    rw [sequence,increment_effect]
    dsimp only
    cases increase h g.count g.amount <;> rfl

def publish (body : SpeciesCaptures.Code) (i a : Nat) : Code Unit :=
  (saveReceiver body i).bind fun _ =>
    .read fun h => .write (put h body.args (.object a)) (.done ())

theorem publish_effect (body i a h) :
    effect (publish body i a) h = (record body ⟨i,a,h⟩).map receipt := by
  rw [publish,sequence,receiver_effect body i a,record]
  cases expose body ⟨i,a,h⟩ <;> rfl

end JsProof.JSCert.Registered.SpeciesCaptureVM
