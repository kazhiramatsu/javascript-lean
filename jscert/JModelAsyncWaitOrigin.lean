import JModelAsyncWaitNotify
import JModelAsyncWaitNotifyEmpty
import JModelAsyncWaitDeadline

/-!
Closed witnesses for the initially vacant key. Use the real promise
and result prototypes from the deadline realm. For the timed example
an already-cancelled timer runs between the two visible reactions.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.AsyncWaitOrigin
open Test262
open AsyncAtomicDeadline (actions Task setup prototypes)
variable {W Q R : Type} {sys : Flow.System W Q R} {w : W}
  {strict nan : Bool} {src : String}

def initial : AtomicNotify.State Unit := ⟨(),fun _ => [],[]⟩
def caller : Nat := 0
def key : Nat := 0
def schedule : List Task := [.check,.timeout,.done]

theorem vacant : initial.waiting key = [] := rfl
theorem order : actions schedule = [.check,.done] := rfl

theorem boundary : AtomicNotify.PassAs nan strict src ↔
    Accepted sys w AtomicNotify.lex AtomicNotify.parse strict src
      (AsyncWaitNotifyEmpty.Evidence caller key initial nan) :=
  AsyncWaitNotifyEmpty.file caller key initial vacant

theorem notify : AsyncAtomicNotify.Pass strict src ↔
    Accepted sys w AsyncAtomicNotify.lex AsyncAtomicNotify.parse strict src
      (fun p => ∃ n, AsyncWaitNotify.Evidence caller key initial prototypes setup p n) :=
  AsyncWaitNotify.file caller key initial prototypes setup vacant

theorem deadline : AsyncAtomicDeadline.Pass strict src ↔
    Accepted sys w AsyncAtomicDeadline.lex AsyncAtomicDeadline.parse strict src
      (fun p => ∃ n, AsyncWaitDeadline.Evidence caller key true initial schedule p n) :=
  AsyncWaitDeadline.file caller key true initial schedule vacant order

end JsProof.JSCert.Registered.AsyncWaitOrigin
