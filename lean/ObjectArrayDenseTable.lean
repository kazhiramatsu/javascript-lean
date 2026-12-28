import ObjectArrayDenseTrace

/-!
Array.prototype.forEach on an ordinary array of fresh rows. Each
row receives a separate object id. The callback may read the row but
cannot affect the indexed data or length. A predicate on a row is
sufficient for the full indexed callback trace, including the original
receiver, callback identity and ascending position.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Objects.ArrayCallback.Dense.Table
open Values

variable {α : Type}

def refs : Nat → List α → List Value
  | _,[] => []
  | start,_::rest => .object start :: refs (start+1) rest

def atRow : List α → Nat → Option α
  | [],_ => none
  | a::_,0 => some a
  | _::xs,n+1 => atRow xs n

theorem length (start : Nat) (xs : List α) : (refs start xs).length = xs.length := by
  induction xs generalizing start with
  | nil => rfl
  | cons x xs ih => rw [refs,List.length_cons,ih,List.length_cons]

theorem refs_slot {xs : List α} {i : Nat} {x : α} (hit : atRow xs i = some x) (start : Nat) :
    Arrays.slot ((refs start xs).map some) i = some (.object (start+i)) := by
  induction xs generalizing start i with
  | nil => cases hit
  | cons y ys ih =>
    cases i with
    | zero => rfl
    | succ i =>
      have next := ih hit (start+1)
      rw [Nat.succ_add] at next
      exact next

theorem rows_all {xs : List α} {p : Value → Bool} (start : Nat)
    (ok : ∀ i x, atRow xs i = some x → p (.object (start+i)) = true) :
    (refs start xs).all p = true := by
  induction xs generalizing start with
  | nil => rfl
  | cons x xs ih =>
    rw [refs,List.all_cons,Bool.and_eq_true]
    refine ⟨ok 0 x rfl,ih (start+1) ?_⟩
    intro i y hit
    rw [Nat.succ_add]
    exact ok (i+1) y hit

theorem from_all {xs : List α} {p : α → Bool} (ok : xs.all p = true)
    {i : Nat} {x : α} (hit : atRow xs i = some x) : p x = true := by
  induction xs generalizing i with
  | nil => cases hit
  | cons y ys ih =>
    obtain ⟨yes,rest⟩ := Bool.and_eq_true_iff.mp ok
    cases i with
    | zero => cases hit;exact yes
    | succ _ => exact ih rest hit

-- Reserve ids 0 and 2 for the array prototype and callback. The
-- auxiliary projections at 3 and 4 are caller-specified plain objects.
def heap (encode : α → Object) (xs : List α) (left right : Object) : Heap Unit :=
  ⟨{} :: buffer (some 0) (refs 5 xs) :: {} :: left :: right :: xs.map encode,()⟩

theorem row_at {xs : List α} {i : Nat} {x : α} (hit : atRow xs i = some x)
    (encode : α → Object) (left right : Object) :
    (heap encode xs left right).node (5+i) = some (encode x) := by
  have core : (Heap.mk (xs.map encode) ()).node i = some (encode x) := by
    induction xs generalizing i with
    | nil => cases hit
    | cons y ys ih =>
      cases i with
      | zero => cases hit;rfl
      | succ _ => exact ih hit
  rw [Nat.add_comm]
  exact core

def predicate (p : α → Bool) (xs : List α) : Value → Bool
  | .object k => decide (5 ≤ k) && (atRow xs (k-5)).any p
  | _ => false

theorem entry {xs : List α} {i : Nat} {x : α} (hit : atRow xs i = some x) (p : α → Bool) :
    predicate p xs (.object (5+i)) = p x := by
  rw [predicate,decide_eq_true (Nat.le_add_right _ _),Nat.add_sub_cancel_left,hit]
  rfl

def Done (encode : α → Object) (xs : List α) (left right : Object)
    (call : Calls Unit) (p : α → Bool) :=
  let h := heap encode xs left right
  let values := refs 5 xs
  Executes (ops call 2 (predicate p xs)) h (request 1 2)
    ⟨.normal .undef,h,events 1 2 0 values⟩ ∧ (events 1 2 0 values).length = xs.length

theorem visits (encode : α → Object) {xs : List α} (left right : Object) (call : Calls Unit)
    {p : α → Bool} (bound : xs.length ≤ Arrays.maxLength) (all : xs.all p = true) :
    Done encode xs left right call p := by
  have size : (refs 5 xs).length ≤ Arrays.maxLength := by rw [length];exact bound
  have every : (refs 5 xs).all (predicate p xs) = true := by
    apply rows_all
    intro i x hit
    rw [entry hit]
    exact from_all all hit
  exact ⟨executes call 2 (proto:=some 0) rfl size every,(count 1 2 0 _).trans (length _ _)⟩

end JsProof.Objects.ArrayCallback.Dense.Table
