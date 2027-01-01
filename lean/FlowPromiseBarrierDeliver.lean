import FlowLinearObserve
import FlowLinearStore
import Test262PromiseBarrierExec

/-!
The per-receipt callback saves its payload before testing it. Each
assertion reads that state separately. The assertion count advances
after the final test, including on a receipt with no additional tests.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.PromiseBarrierComposition
open PromiseBarrier
open Flow.Linear (effect machine expansion fetch insist store store_then store_bind store_iff)

abbrev Code := Flow.Linear.Code World

def observations (m : Method) (p : Option Payload) (qs : List Observation) :=
  qs.map fun q => fun w : World => w.holds m p q

theorem observations_eq (m : Method) (p : Option Payload) (qs : List Observation) (w : World) :
    (observations m p qs).all (· w) = qs.all (w.holds m p) := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    change (w.holds m p q && (observations m p qs).all (· w)) = _
    rw [ih]
    rfl

def verify (m : Method) (p : Option Payload) (qs : List Observation) : Code Unit :=
  Flow.Linear.observe (observations m p qs) <|
    .read fun w => .write {w with assertions := w.assertions + qs.length} (.done ())

theorem verify_eq (m : Method) (p : Option Payload) (qs : List Observation) (w : World) :
    store (verify m p qs) w = w.verify m p qs := by
  rw [store,verify,Flow.Linear.observe_eq,observations_eq,World.verify]
  cases qs.all (w.holds m p) <;> rfl

def deliver (f : File) (r : Receipt) : Code Unit :=
  .read fun w => fetch (f.handler.accept r) fun result =>
    .write (w.credited r result.1) (verify f.method (some r.payload) result.2)

theorem deliver_eq (f : File) (r : Receipt) (w : World) :
    store (deliver f r) w = w.deliver f r := by
  rw [deliver,Flow.Linear.store_read,World.deliver]
  cases f.handler.accept r with
  | none => rfl
  | some pair =>
    obtain ⟨save,tests⟩ := pair
    exact verify_eq _ _ tests (w.credited r save)

theorem deliver_iff {f : File} {r : Receipt} {w t : World} :
    Flow.Runs machine (deliver f r) w () t ↔ Delivered w f r t :=
  store_iff.trans ((congrArg (· = some t) (deliver_eq f r w)).to_iff.trans
    PromiseBarrier.deliver_iff)

def dispatch (f : File) (c : Change) : Signal → Code Unit
  | .wait | .duplicate => .done ()
  | .publish ys =>
    let receipt := f.payment c ys
    .read fun w => .write (w.prepare receipt) (deliver f receipt)

theorem dispatch_eq (f : File) (c : Change) (sig : Signal) (w : World) :
    store (dispatch f c sig) w = w.onSignal f c sig := by
  cases sig with
  | wait | duplicate => rfl
  | publish ys => exact deliver_eq f _ (w.prepare (f.payment c ys))

end JsProof.Test262.PromiseBarrierComposition
