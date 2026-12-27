import ObjectDenseForEach
import Test262TypedArrayOrdinaryKeys

/-! A dense array of keys uses the existing Array.forEach semantics.
Each visit receives the actual text from the dense array. Its fresh
receiver and fresh local symbols are private to that visit. The two
shared prototype projections are restored after every callback. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.TypedArrayOrdinary
open Objects
open Values (Datum Text)

def visit (h : Store) (ops : List Action) (off : Bool) : DenseForEach.Body Unit :=
  fun _ value _ => match value with
    | .text arg => if once h ops off arg then some () else none
    | _ => none

def items (keys : List Text) := keys.map Datum.text

theorem traversal (keys : List Text)
    (valid : ∀ k ∈ keys, Callback h ops off k) (startAt : Nat) :
    DenseForEach.Traversed (visit h ops off) startAt (items keys) () () := by
  induction keys generalizing startAt with
  | nil => exact .nil
  | cons k rest ih =>
    refine .cons ?_ (ih (fun name hit => valid name (.tail _ hit)) _)
    change (if once h ops off k then some () else none) = _
    rw [ite_eq_left (callback_iff.mpr (valid _ (.head _)))]

def Dense (h : Store) (ops : List Action) (off : Bool) (keys : List Text) : Prop :=
  let xs := items keys
  ArrayCallback.Executes (DenseForEach.ops (visit h ops off))
    (DenseForEach.heap 0 xs () true) DenseForEach.request
    ⟨.normal .undef,DenseForEach.heap xs.length [] (),DenseForEach.events 0 xs⟩

theorem executed (keys : List Text) (small : keys.length ≤ ArraySearch.limit)
    (valid : ∀ k ∈ keys, Callback h ops off k) : Dense h ops off keys := by
  have bound : (items keys).length ≤ ArraySearch.limit := by rw [items,List.length_map];exact small
  exact (traversal keys valid 0).executed bound

inductive Execution (h : Store) (ops : List Action) (off : Bool) : Option (List Text) → Prop where
  | single : Callback h ops off [] → Execution h ops off none
  | multiple : keys.length ≤ ArraySearch.limit → (∀ k ∈ keys, Callback h ops off k) →
      Dense h ops off keys → Execution h ops off (some keys)

def batch (h : Store) (ops : List Action) (off : Bool) : Option (List Text) → Bool
  | none => once h ops off []
  | some keys => decide (keys.length ≤ ArraySearch.limit) && keys.all (once h ops off)

theorem execution_iff : batch h ops off args = true ↔ Execution h ops off args := by
  cases args with
  | none =>
    constructor
    · intro one;exact .single (callback_iff.mp one)
    · intro trace
      cases trace with
      | single ok => exact callback_iff.mpr ok
  | some keys =>
    rw [batch,Bool.and_eq_true,decide_eq_true_iff,Values.checked_all]
    constructor
    · rintro ⟨bound,ok⟩
      have visits := fun k hit => callback_iff.mp (ok k hit)
      exact .multiple bound visits (executed keys bound visits)
    · intro trace
      cases trace with
      | multiple small visits _ => exact ⟨small,fun k hit => callback_iff.mpr (visits k hit)⟩

end JsProof.Test262.TypedArrayOrdinary
