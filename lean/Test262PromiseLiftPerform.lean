import Test262PromiseLiftSpecies

/-!
Promise.prototype.then checks the internal brand before any constructor access. The selected constructor takes exactly one capability executor. On success the generic ledger allocates the child and appends a subscription or a reaction job.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.PromiseLift
open Objects (ObjectId)

def next (s : Ledger) (a b : Val) : Registration := ⟨s.fresh,a,b⟩

def link (s : Ledger) (source : Nat) (a b : Val) : Option Ledger :=
  s.alloc.subscribe source (next s a b)

theorem pending_link {w : Ledger} {id : Nat} {ks : List Registration}
    (old : id < w.fresh) (pending : w.lookup id = some (.pending ks)) (a b : Val) :
    ∃ u, link w id a b = some u ∧
      u.lookup id = some (.pending (ks ++ [next w a b])) ∧
      u.lookup w.fresh = some (.pending []) ∧
      u.queue = w.queue ∧ u.unhandled = w.unhandled ∧ u.fresh = w.fresh + 1 := by
  have hit := Async.State.subscribe_pending ((w.alloc_preserves _ old).trans pending) (next w a b)
  refine ⟨_,hit,Async.State.put_here ..,?_,rfl,rfl,rfl⟩
  exact (w.alloc.put_other _ _ _ (Nat.ne_of_lt old)).trans w.allocated

theorem settled_link {w : Ledger} {id : Nat} {r : Async.Outcome}
    (old : id < w.fresh) (settled : w.lookup id = some (.settled r)) (a b : Val) :
    ∃ u, link w id a b = some u ∧
      u.lookup id = some (.settled r) ∧ u.lookup w.fresh = some (.pending []) ∧
      u.queue = w.queue ++ [(next w a b,r)] ∧ u.unhandled = w.unhandled.erase id ∧
      u.fresh = w.fresh + 1 := by
  have same := (w.alloc_preserves _ old).trans settled
  exact ⟨_,Async.State.subscribe_settled same (next w a b),same,w.allocated,rfl,rfl,rfl⟩

def executorBody : PromiseExecutor.Body := [.invoke (.both .callback .callback)]
def execute := PromiseExecutor.runBody {} executorBody

theorem constructed : PromiseExecutor.Evaluate {} executorBody execute ∧
    execute.error = none ∧ execute.state.cells.callable = true :=
  ⟨PromiseExecutor.runBody_evaluates ..,rfl,rfl⟩

def installed (h : Heap) (id : ObjectId) (w : Ledger) : Heap :=
  let parent := if id == subclass then derivedProto else proto
  let objs := h.setNode child {prototype := some parent}
  let after := log objs (.registered h.extra.ledger.fresh)
  {after with extra := {after.extra with ledger := w}}

def create (a b chosen : Val) (h : Heap) : Option End := do
  let .object id := chosen | none
  let t := log h (.create id child [.object executor])
  if id == fails then return (.throwValue (.object errorId),t)
  guard (id == native || id == subclass)
  guard (execute.error.isNone && execute.state.cells.callable)
  let w ← link t.extra.ledger 0 a b
  return (.normal (.object child),installed t id w)

def perform (base : Target) (a b : Val) (h : Heap) : ResultOf Val :=
  if base.branded then
    resume (species h base.location base.value) (create a b)
  else some (.typeError,h)

theorem entry_check (base : Target) (a b : Val) (h : Heap) (unbranded : base.branded = false) :
    perform base a b h = some (.typeError,h) := by
  rw [perform,unbranded]
  rfl

theorem poison_before_registration (base : Target) (a b e : Val) (h k : Heap)
    (brand : base.branded = true)
    (fault : species h base.location base.value = some (.throwValue e,k)) :
    perform base a b h = some (.throwValue e,k) := by
  rw [perform,brand,fault]
  rfl

theorem throwing_constructor (a b : Val) (h : Heap) :
    create a b (.object fails) h =
      some (.throwValue (.object errorId),log h (.create fails child [.object executor])) := rfl

theorem registration {a b : Val} {id : ObjectId} {h : Heap} {w : Ledger}
    (allowed : id = native ∨ id = subclass)
    (ok : link h.extra.ledger 0 a b = some w) :
    create a b (.object id) h =
      some (.normal (.object child),installed (log h (.create id child [.object executor])) id w) := by
  have stage : create a b (.object id) h =
      (link h.extra.ledger 0 a b >>= fun state =>
        some (.normal (.object child),installed (log h (.create id child [.object executor])) id state)) := by
    rcases allowed with rfl|rfl <;> rfl
  rw [stage,ok]
  rfl

end JsProof.Test262.PromiseLift
