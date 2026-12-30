import Test262AggregateIterDispatch

/-!
A single unbounded iterator step increments the counter and constructs a fresh result. Reading done can stop the expansion before the value getter runs. Otherwise the getter pushes the new counter and returns undefined.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AggregateIter
open JsProof.Values JsProof.Objects
open GlobalVisibility (ascii varKey)
open ErrorRender (text)
open ErrorCause (hidden)
open Assignment.Closing (Hooks)
open Keyed.Constructor (Reason nextKey doneKey valueKey)

def counter (limit : Nat) := started (.counter limit)
def active (limit : Nat) := (openIterator (.counter limit) (counter limit)).2
def stream : Iteration.Record := ⟨31,.object 27⟩
def counterOps (limit : Nat) := Iteration.operations (hooks (.counter limit)) true root symbol

theorem acquire (limit : Nat) :
    Spread.acquire (counterOps limit) (counter limit) = .ready stream (active limit) ∧
    (active limit).extra.iterator = some stream.iterator ∧ (active limit).extra.count = 0 ∧
    (active limit).extra.calls = [.iterator] ∧ (active limit).extra.values = [] :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

def result (h : Store) (limit : Nat) := (advance (.counter limit) h).2
def send (h : Store) := push (mark h .value) h.extra.count

theorem live_result (h : Store) (limit : Nat) :
    let u := result h limit
    u.node h.nodes.length = some (counted (h.extra.count + 1) limit) ∧
    u.extra.iterator = h.extra.iterator ∧ u.extra.count = h.extra.count + 1 ∧
    u.extra.calls = h.extra.calls ++ [.next] ∧ u.extra.values = h.extra.values ∧
    u.extra.current = some h.nodes.length ∧ u.extra.unsupported = h.extra.unsupported :=
  ⟨h.node_allocate _,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem read_done (h : Store) (limit : Nat) :
    (counterOps limit).done (result h limit) h.nodes.length =
      (.ok (decide (h.extra.count + 1 = limit)),result h limit) := by
  let u := result h limit
  have node := (live_result h limit).1
  have enough : 1 ≤ u.nodes.length := Nat.le_trans (Nat.succ_le_succ (Nat.zero_le _)) (Heap.node_lt node)
  let b := decide (h.extra.count + 1 = limit)
  have d : (counted (h.extra.count + 1) limit).own doneKey = some (.fresh (.primitive (.flag b))) :=
    (Object.own_put_other _ (by decide : doneKey ≠ valueKey) _).trans (Object.own_put _ _ _)
  have r : Get (dispatch (.counter limit)) u h.nodes.length doneKey (.object h.nodes.length)
      1 (.normal (.primitive (.flag b)),u) := ⟨_,.own node d,.data⟩
  change Iteration.done (hooks (.counter limit)) u h.nodes.length = _
  unfold Iteration.done Iteration.read hooks
  dsimp only
  rw [get_iff.mp (r.mono enough)]
  rfl

theorem read_value (h : Store) (limit : Nat) :
    (counterOps limit).value (result h limit) h.nodes.length = (.ok .undef,send (result h limit)) := by
  let u := result h limit
  have node := (live_result h limit).1
  have enough : 1 ≤ u.nodes.length := Nat.le_trans (Nat.succ_le_succ (Nat.zero_le _)) (Heap.node_lt node)
  have r : Get (dispatch (.counter limit)) u h.nodes.length valueKey (.object h.nodes.length)
      1 (dispatch (.counter limit) 28 (.object h.nodes.length) [] u) :=
    ⟨_,.own node (Object.own_put _ _ _),.getter⟩
  have hit : dispatch (.counter limit) 28 (.object h.nodes.length) [] u = (.normal .undef,send u) := by
    rw [dispatch,ite_eq_left (show u.extra.current = some h.nodes.length from rfl)];rfl
  rw [hit] at r
  change Iteration.read (hooks (.counter limit)) valueKey u h.nodes.length = _
  unfold Iteration.read hooks
  dsimp only
  rw [get_iff.mp (r.mono enough)]
  rfl

theorem one_step {h : Store} (activeIterator : h.extra.iterator = some stream.iterator)
    (limit : Nat) :
    Spread.stepValue (counterOps limit) stream h =
      if h.extra.count + 1 = limit then .stop .exhausted (result h limit)
      else .item .undef (send (result h limit)) := by
  have go : (counterOps limit).advance h stream.iterator stream.method =
      (.ok h.nodes.length,result h limit) := by
    have call : dispatch (.counter limit) 27 (.object stream.iterator) [] h = advance (.counter limit) h := by
      rw [dispatch,ite_eq_left activeIterator]
    change Iteration.advance (hooks (.counter limit)) h stream.iterator (.object 27) = _
    unfold Iteration.advance Keyed.Constructor.call hooks
    dsimp only
    rw [call]
    rfl
  rw [Spread.stepValue,go]
  dsimp only
  rw [read_done]
  by_cases yes : h.extra.count + 1 = limit
  · rw [ite_eq_left yes,decide_eq_true yes]
  · rw [ite_eq_right yes,decide_eq_false yes]
    dsimp only
    rw [read_value]

end JsProof.Test262.AggregateIter
