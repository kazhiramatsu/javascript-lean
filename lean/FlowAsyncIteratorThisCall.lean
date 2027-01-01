import FlowAsyncIteratorConstructReply
import FlowCallbackReceiver
import FlowLinearObserve
import FlowLinearIsolate
import Test262AsyncIteratorThisCall

/-! The mapper receives exactly two arguments. Its receiver is bound
before projection checks execute against the resulting memory. The next
reaction is enqueued only once the updated heap and call are published. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncIteratorThisComposition
open AsyncIteratorThis
open AsyncIteratorConstruct (Active World Event unit delivered)
open AsyncIteratorConstructComposition (Action ready pull write finish)
open Flow.Linear (effect store sequence store_bind store_fetch store_then
  store_read store_write store_test fetch require store_require insist
  store_on store_lookup store_after continue_eq)
open FromSyncComposition (allocate on attach settle)
open Values (Datum)
open Objects Iteration
open IteratorCells (Memory)
open IteratorCells.Id (source)
open Assign (indexKey)
open GeneratorMeta (V)
open AsyncIteratorCopy (request)
open Keyed.Constructor (doneKey valueKey)
open Assignment.Closing (returnKey)
open GeneratorMeta (key)

def tests (self : V) (cs : List Claim) : List (Memory → Bool) :=
  cs.map fun test h => test.run h self

theorem tests_eq (self : V) (cs : List Claim) (h : Memory) :
    (tests self cs).all (· h) = cs.all (Claim.run h self) := by
  induction cs with
  | nil => rfl
  | cons x xs ih =>
    change (x.run h self && (tests self xs).all (· h)) = _
    rw [ih,List.all_cons]

def invoke (mode : Bool) (c : Loop) (args : List V) : Flow.Linear.Code Memory Unit :=
  (Flow.CallbackReceiver.bind box IteratorCells.Id.global mode c.receiver).bind fun self =>
    match args with
    | [_,_] => Flow.Linear.observe (tests self c.claims) (.done ())
    | _ => .blocked "mapper argument count"

theorem invoke_eq (mode : Bool) (c : Loop) (h : Memory) (args : List V) :
    store (invoke mode c args) h = invocation mode c h args := by
  rw [invoke,store_bind,Flow.CallbackReceiver.bind_eq,invocation,AsyncIteratorThis.bind]
  apply continue_eq; rintro ⟨self,t⟩
  match args with
  | [x,k] =>
    change store (Flow.Linear.observe _ (.done ())) t = _
    rw [Flow.Linear.store,Flow.Linear.observe_eq,tests_eq]
    dsimp only
    cases c.claims.all (Claim.run t self) <;> rfl
  | [] | [_] | _::_::_::_ => rfl

theorem checked {mode : Bool} {c : Loop} {args : List V} {h t : Memory}
    (run : Flow.VM.Trace Flow.Linear.expansion
      (Flow.VM.start (invoke mode c args) h) (Flow.VM.start (.done ()) t)) :
    ∃ self x k, args = [x,k] ∧ ArrayCallback.BindsThis box IteratorCells.Id.global h
      mode c.receiver self t ∧ ∀ p, p ∈ c.claims → Correct t self p := by
  have call := Flow.Linear.store_iff.mp (Flow.VM.execution_iff.mp run)
  rw [invoke_eq] at call
  exact confirmed call

def send (mode : Bool) (c : Loop) (a : Active) (dst k : Nat) (v : V) : Action :=
  let args := arguments v k
  (Flow.Linear.isolate a.heap (invoke mode c args)).bind fun (_,h) =>
    .read fun s =>
      .write (AsyncIteratorConstruct.store s {a with heap := h,calls := a.calls ++ [args]})
        (ready dst (.element k) unit)

theorem send_eq (mode : Bool) (c : Loop) (s : World) (a : Active) (dst k : Nat) (v : V) :
    store (send mode c a dst k v) s = dispatch mode c s a dst k v := by
  rw [send,store_bind,Flow.Linear.isolate_eq,Flow.Linear.store_effect,invoke_eq,dispatch]
  dsimp only
  cases invocation mode c a.heap (arguments v k) with
  | none => rfl
  | some h => exact AsyncIteratorConstructComposition.ready_eq _ _ _ _

end JsProof.Test262.AsyncIteratorThisComposition
