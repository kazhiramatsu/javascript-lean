import FlowAsyncIteratorCopyPull
import Test262AsyncIteratorIsolationJobs

/-! A mutation is active when the result is checked. Restoration is
ordered after that check but before the listener settles. Indexed
reads use the array collector and disallow all iterator messages. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncIteratorIsolationComposition
open AsyncIteratorIsolation
open Flow.Linear (effect store sequence store_bind store_fetch store_then
  store_read store_write store_test fetch require store_require insist
  store_on store_lookup store_after continue_eq)
open FromSyncComposition (allocate on attach settle)
open Values (Datum)
open Objects Iteration
open IteratorCells (Memory)
open IteratorCells.Id (source)
open Assign (indexKey)
open AsyncIteratorCopy (Ready World Handler start listen withHeap delivered success check)
open AsyncIteratorCopyComposition (Action pull)

def prepare (p : AsyncIteratorIsolation.Program) : Flow.Linear.Query.Op Ready :=
  fetch p.site.install fun h =>
    let (id,t) := h.allocate p.input
    fetch (AsyncIteratorCopy.route (.object id) t) fun
    | (.indexed i n,u) => insist (decide (id = i ∧ n = p.length)) <|
      fetch (IteratorCells.arrayTarget u (some n)) fun
      | (.normal dst,w) => .done ⟨⟨w,[]⟩,.indexed i n,dst⟩
      | _ => .blocked "array construction failed"
    | _ => .blocked "indexed input required"

theorem prepare_eq (p : AsyncIteratorIsolation.Program) :
    Flow.Linear.Query.eval (prepare p) = p.prepare := by
  rw [prepare,Program.prepare,Flow.Linear.Query.lookup]
  apply continue_eq; intro h
  dsimp only
  rw [Flow.Linear.Query.lookup]
  apply continue_eq; rintro ⟨way,u⟩
  cases way with
  | sync => rfl
  | indexed =>
    dsimp only
    rw [Flow.Linear.Query.test]
    apply continue_eq; intro
    rw [Flow.Linear.Query.lookup]
    apply continue_eq; rintro ⟨out,w⟩
    cases out <;> rfl

def restore (p : AsyncIteratorIsolation.Program) (src dst : Nat) (out : Async.Outcome) : Action :=
  insist (decide (src = 0 ∧ dst = 1 ∧ out = delivered)) <| .read fun s =>
    insist (!s.extra.compared && check s p.result && untouched p.site s.extra.ready.heap) <|
      fetch (p.site.restore s.extra.ready.heap) fun h =>
        let t := withHeap s h
        .write t (.write {t with extra := {t.extra with compared := true}} (settle dst success))

theorem restore_eq (p : AsyncIteratorIsolation.Program) (s : World) (src dst : Nat)
    (out : Async.Outcome) :
    store (restore p src dst out) s = AsyncIteratorIsolation.restore p s src dst out := by
  rw [restore,store_test,store_read,store_test,AsyncIteratorIsolation.restore]
  apply continue_eq; intro
  apply continue_eq; intro
  apply store_lookup; intro
  exact FromSyncComposition.settle_eq _ _ _

theorem restored {p : AsyncIteratorIsolation.Program} {src dst out} {s t : World}
    (run : Flow.Runs Flow.Linear.machine (restore p src dst out) s () t) :
    src = 0 ∧ dst = 1 ∧ out = delivered ∧ check s p.result = true ∧
    untouched p.site s.extra.ready.heap = true ∧
    p.site.restore s.extra.ready.heap = some t.extra.ready.heap ∧
    t.extra.compared = true ∧ t.extra.calls = s.extra.calls ∧
    s.tasks.settle 1 success = some t.tasks :=
  AsyncIteratorIsolation.restored ((restore_eq _ _ _ _ _).symm.trans (Flow.Linear.store_iff.mp run))

def dispatch (p : AsyncIteratorIsolation.Program) (src dst : Nat) (k : Handler)
    (out : Async.Outcome) : Action :=
  match k with
  | .compare => restore p src dst out
  | .next _ => .blocked "unexpected iterator"
  | .element i => require (dst = 0) <|
    match out with
    | .fulfilled (.scalar d) => AsyncIteratorCopyComposition.write i d
    | _ => .blocked "unexpected indexed value"
  | .notify => require (src = 1 ∧ out = success) <| .read fun s =>
    .write {s with extra := {s.extra with calls := s.extra.calls ++ [[]]}} (settle dst success)

theorem handles (p : AsyncIteratorIsolation.Program) :
    FromSyncComposition.Handles (dispatch p) (handle p) := by
  intro s src dst action out
  cases action with
  | next => rfl
  | compare => exact restore_eq _ _ _ _ _
  | notify =>
    dsimp only [dispatch,handle,AsyncIteratorCopy.handle]
    rw [store_require,store_read,store_write,FromSyncComposition.settle_eq]
  | element =>
    dsimp only [dispatch,handle,AsyncIteratorCopy.handle]
    rw [store_require]
    apply continue_eq; intro
    cases out with
    | fulfilled v =>
      cases v with
      | scalar => exact AsyncIteratorCopyComposition.write_eq _ _ _
      | _ => rfl
    | rejected => rfl

end JsProof.Test262.AsyncIteratorIsolationComposition
