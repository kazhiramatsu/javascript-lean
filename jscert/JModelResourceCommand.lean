import JModelResourceExpression

/-!
The throw assertion allocates its closure before invoking the method.
It creates the error on the exceptional heap and then reads its actual
constructor. A failing check has no transition to a later command.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 900000
set_option exponentiation.threshold 4096
namespace JsProof.JSCert.Registered.Disposable
open Objects Test262 Test262.ResourceStack
open GeneratorMeta (V key flag)
open Flow (Runs)
open Flow.Linear (Code machine effect fetch require require_eq sequence lookup action)
variable {k : Family} {m t u : Machine} {i : ObjectId} {x : String} {op : Method}

open Flow.Linear (store store_iff store_read store_write store_require store_bind store_fetch)

def throws (k : Family) (x : String) (op : Method) (err : Resources.Failure) :
    Code Machine Unit :=
  .read fun s =>
    let (name,ctorId,_) := exception err
    require (load k s.heap 2 name = some (.object ctorId)) <|
    .write {s with heap := (makeFunction false s.heap).2} <|
    (invoke k x op).bind fun
      | .error (.builtin actual) => .read fun r =>
        let (e,h) := ResourcePromise.makeError (exception actual).2.2 r.heap
        .write {r with heap := h} <|
        require (load k h e "constructor" = some (.object ctorId)) (.done ())
      | _ => .blocked "expected a built-in error"

theorem throws_eq (k : Family) (x : String) (op : Method) (err : Resources.Failure)
    (s : Machine) : store (throws k x op err) s = caught k s x op err := by
  rw [throws,store_read,store_require]
  apply continueAt
  intro _
  rw [store_write,store_bind,invoke_eq]
  apply continueAt
  rintro ⟨(p|v),r⟩
  · cases p with
    | builtin actual =>
      dsimp only
      rw [store_read,store_write,store_require]
      rfl
    | thrown => rfl
  · rfl

def command (k : Family) : ResourceStack.Command → Code Machine Unit
  | .bind name e => (expression k e).bind fun v => .read fun s =>
    fetch (GlobalVar.place 2 s.heap (key name) v) fun h => .write {s with heap := h} (.done ())
  | .discard x op => (valueOf k x op).bind fun _ => .done ()
  | .same e a => (expression k e).bind fun v => (expectation k a).bind fun w =>
    require (same v w) (.done ())
  | .throws x op err => throws k x op err
  | .distinct x y => .read fun s =>
    fetch (ref k s x) fun i => fetch (ref k s y) fun j => require (i ≠ j) (.done ())
  | .instance x => .read fun s => require (isInstance k s x = some true) (.done ())

theorem command_eq (k : Family) (c : ResourceStack.Command) (s : Machine) :
    store (command k c) s = execute k s c := by
  cases c with
  | bind name e =>
    rw [command,store_bind,expression_eq]
    apply continueAt
    intro r
    rw [store_read,store_fetch]
    rfl
  | discard x op =>
    rw [command,store_bind,valueOf_eq,execute]
    cases success k s x op <;> rfl
  | same e a =>
    rw [command,store_bind,expression_eq]
    apply continueAt
    intro r
    rw [store_bind,expectation_eq]
    apply continueAt
    intro w
    rw [store_require]
    rfl
  | throws => exact throws_eq ..
  | distinct x y =>
    rw [command,store_read,store_fetch]
    apply continueAt
    intro i
    rw [store_fetch]
    apply continueAt
    intro j
    rw [store_require]
    rfl
  | «instance» =>
    rw [command,store_read,store_require]
    rfl

theorem command_iff {c : ResourceStack.Command} :
    Runs machine (command k c) m () t ↔ execute k m c = some t := by
  rw [store_iff,command_eq]

theorem observed {c : ResourceStack.Command} (strict : Bool)
    (step : Runs machine (command k c) m () t) :
    Checked k strict m c t := checked (command_iff.mp step) strict

end JsProof.JSCert.Registered.Disposable
