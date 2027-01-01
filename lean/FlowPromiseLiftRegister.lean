import FlowPromiseLiftLookup
import FlowPromiseExecutorBody
import Test262PromiseLiftPerform

/-!
Construction records the chosen constructor and executor before checking
whether it throws. The executor runs with private capability cells. The
child is allocated before the subscription or reaction is installed.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.PromiseLiftComposition
open PromiseLift
open Objects (ObjectId)
open Flow.Linear (Code effect store machine expansion fetch insist)


def subscribe (id : ObjectId) (a b : Val) : Call :=
  .read fun h =>
    let w := h.extra.ledger
    .write {h with extra := {h.extra with ledger := w.alloc}} <|
      .read fun t => fetch (t.extra.ledger.subscribe 0 (next w a b)) fun u =>
        .write (installed h id u) (.done (.normal (.object child)))

theorem subscribe_eq (id : ObjectId) (a b : Val) (h : Heap) :
    effect (subscribe id a b) h =
      (link h.extra.ledger 0 a b >>= fun w =>
        some (.normal (.object child),installed h id w)) := by
  rw [subscribe,effect,effect,effect,Flow.Linear.lookup]
  rfl

def spawn (a b : Val) : Val → Call
  | .object id =>
    .read fun h => .write (log h (.create id child [.object executor])) <|
      if id == fails then .done (.throwValue (.object errorId))
      else insist (id == native || id == subclass) <|
        (PromiseExecutorComposition.construct executorBody).bind fun result =>
          insist (result.error.isNone && result.state.cells.callable) (subscribe id a b)
  | _ => .blocked "constructor not an object"

theorem spawn_eq (a b v : Val) (h : Heap) :
    effect (spawn a b v) h = create a b v h := by
  cases v with
  | object id =>
    rw [spawn,effect,effect,create]
    dsimp only
    cases (id == fails) with
    | true => rfl
    | false =>
      cases (id == native || id == subclass) with
      | false => rfl
      | true =>
        rw [ite_eq_right (by decide : ¬false = true),insist,ite_eq_left rfl,
          Flow.Linear.sequence,PromiseExecutorComposition.construct_eq]
        exact subscribe_eq id a b (log h (.create id child [.object executor]))
  | _ => rfl

def thenCall (base : Target) (a b : Val) : Call :=
  if base.branded then
    Flow.ObjectEffect.next (lookup base.location base.value) (spawn a b)
  else .done .typeError

theorem then_eq (base : Target) (a b : Val) (h : Heap) :
    effect (thenCall base a b) h = perform base a b h := by
  rw [thenCall,perform]
  cases base.branded with
  | false => rfl
  | true =>
    rw [ite_eq_left rfl,ite_eq_left rfl,next_eq (spawn_eq a b),lookup_eq]

theorem poison_no_registration (base : Target) (a b e : Val) (h t : Heap)
    (branded : base.branded = true)
    (failed : effect (lookup base.location base.value) h = some (.throwValue e,t)) :
    Flow.VM.Trace expansion (Flow.VM.start (thenCall base a b) h)
      (Flow.VM.start (.done (.throwValue e)) t) := by
  rw [Flow.Linear.trace_iff,then_eq]
  rw [lookup_eq] at failed
  exact poison_before_registration base a b e h t branded failed

end JsProof.Test262.PromiseLiftComposition
