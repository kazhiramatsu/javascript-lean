import Test262AsyncPromise

/-!
A single native promise can settle before or after its subscriber is installed. For an arbitrary existing state, both orders preserve all unrelated promises and enqueue the same reaction behind every previous job. HostPromiseRejectionTracker may flag an earlier rejection transiently. Subscribing to that rejection removes precisely that flag. This is a terminal-state property and imposes no guarantee on host notification timing.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DynamicStreams
open Async (Outcome State)
variable {α : Type}

-- Early publication may transiently mark the rejection as unhandled.
def rendezvous (s : State α) (i : Nat) (early : Bool) (k : α) (r : Outcome) :
    Option (State α) := do
  if early then (← s.settle i r).subscribe i k
  else (← s.subscribe i k).settle i r

structure Delivered (s t : State α) (i : Nat) (k : α) (r : Outcome) : Prop where
  count : t.fresh = s.fresh
  queue : t.queue = s.queue ++ [(k,r)]
  quiet : t.unhandled = s.unhandled
  result : t.lookup i = some (.settled r)
  keep : ∀ j, i ≠ j → t.lookup j = s.lookup j

private theorem erased (i : Nat) (is : List Nat) : (i :: is).erase i = is := by
  rw [List.erase_cons]
  change (if decide (i = i) = true then _ else _) = _
  rw [ite_eq_left (decide_eq_true rfl)]

private theorem unchanged {i : Nat} {is : List Nat} (fresh : i ∉ is) : is.erase i = is := by
  induction is with
  | nil => rfl
  | cons j is ih =>
    have ne : j ≠ i := fun eq => fresh (eq ▸ List.Mem.head _)
    have tail : i ∉ is := fun h => fresh (.tail _ h)
    rw [List.erase_cons]
    change (if decide (j = i) = true then _ else _) = _
    rw [decide_eq_false ne]
    exact congrArg (List.cons j) (ih tail)

theorem delivery {s : State α} {i} {r : Outcome} (pending : s.lookup i = some (.pending []))
    (clean : i ∉ s.unhandled) (ok : r.supported = true) (early : Bool) (k : α) :
    ∃ t, rendezvous s i early k r = some t ∧ Delivered s t i k r := by
  cases early with
  | true =>
    let mid := s.notify i [] r
    have settled : mid.lookup i = some (.settled r) := s.put_here i _
    have issue : rendezvous s i true k r =
        some {mid with queue := mid.queue ++ [(k,r)],unhandled := mid.unhandled.erase i} := by
      change (s.settle i r >>= fun t => t.subscribe i k) = _
      rw [Async.State.settle_pending pending r ok]
      exact Async.State.subscribe_settled settled k
    refine ⟨_,issue,rfl,?_,?_,settled,fun j ne => s.notify_preserves i j [] r ne⟩
    · change s.queue ++ [] ++ [(k,r)] = _
      rw [List.append_nil]
    · change (if (r.isRejection && true) = true then i :: s.unhandled
        else s.unhandled).erase i = _
      cases h : r.isRejection with
      | true => exact erased i _
      | false => exact unchanged clean
  | false =>
    let mid := s.put i (.pending [k])
    have active : mid.lookup i = some (.pending [k]) := s.put_here i _
    have issue : rendezvous s i false k r = some (mid.notify i [k] r) := by
      change (s.subscribe i k >>= fun t => t.settle i r) = _
      rw [Async.State.subscribe_pending pending k]
      exact Async.State.settle_pending active r ok
    refine ⟨_,issue,rfl,rfl,?_,mid.put_here _ _,?_⟩
    · cases r <;> rfl
    · intro j ne
      rw [Async.State.notify_preserves _ _ _ _ _ ne]
      exact s.put_other i j _ ne

theorem transient {s : State α} {i} (pending : s.lookup i = some (.pending []))
    (reason : Async.Value) :
    (s.settle i (.rejected reason)).map Async.State.unhandled =
      some (i :: s.unhandled) := by
  rw [Async.State.settle_pending pending _ rfl]; rfl

theorem observationally_same {s : State α} {i} {r : Outcome}
    (pending : s.lookup i = some (.pending [])) (clean : i ∉ s.unhandled)
    (ok : r.supported = true) (k : α) :
    ∃ x y, rendezvous s i true k r = some x ∧ rendezvous s i false k r = some y ∧
      x.queue = y.queue ∧ x.unhandled = y.unhandled ∧ ∀ j, x.lookup j = y.lookup j := by
  obtain ⟨x,before,left⟩ := delivery pending clean ok true k
  obtain ⟨y,after,right⟩ := delivery pending clean ok false k
  refine ⟨x,y,before,after,left.queue.trans right.queue.symm,
    left.quiet.trans right.quiet.symm,?_⟩
  intro j
  by_cases same : i = j
  · subst j; exact left.result.trans right.result.symm
  · exact (left.keep j same).trans (right.keep j same).symm

inductive Job where
  | loader | unwrap | iterate | yieldValue | returned | consume | notify
  deriving Repr, DecidableEq

abbrev Engine := State Job

-- One observable edge projected to a fresh local address. The ambient
-- preservation theorem above applies when embedded in a larger table.
def awaitResult (k : Job) (early : Bool) (r : Outcome) : Option Outcome := do
  let s ← rendezvous ({} : Engine).alloc 0 early k r
  let [(actual,reply)] := s.queue | none
  guard (actual = k)
  guard s.unhandled.isEmpty
  return reply

theorem awaited {r : Outcome} (ok : r.supported = true) (k : Job) (early : Bool) :
    awaitResult k early r = some r := by
  obtain ⟨t,exec,delivered⟩ := delivery (({} : Engine).allocated) (by intro h; cases h) ok early k
  have heap : t.unhandled = [] := delivered.quiet
  have queue : t.queue = [(k,r)] := delivered.queue
  change rendezvous ({} : Engine).alloc 0 early k r = some t at exec
  rw [awaitResult,exec,Option.bind_eq_bind,Option.bind_some,queue]
  dsimp only
  rw [heap]
  cases k <;> rfl

end JsProof.Test262.DynamicStreams
