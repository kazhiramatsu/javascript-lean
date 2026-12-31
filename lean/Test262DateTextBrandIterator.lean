import Test262DateTextBrandEffects
import ObjectIteratorIndexedDrain

/-! The iterators use a snapshot of the immutable receiver table.
TypeError allocations are recorded separately. No prototype or element
writes are possible between the synchronous callbacks. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
set_option maxHeartbeats 2200000
namespace JsProof.Test262.DateTextBrand
open Objects Dates
open DateNoSlot (realm Ready W)
open GeneratorMeta (key V)
open Dates.CallNow (Reading)
open Iteration

def zero : Reading := ⟨0,by change -limit ≤ 0 ∧ 0 ≤ limit;decide⟩
def view := (proxy zero).heap

theorem same_view (now : Reading) : (proxy now).heap = view := rfl

def arrayOf (xs : List V) :=
  Arrays.build (some realm.arrayProto) xs.length (xs.map some)
def ops : Indexed.Ops Nat := Indexed.plain ⟨realm.objectProto,realm.arrayProto⟩
def source (xs : List V) :=
  Indexed.start (view.allocate (arrayOf xs)).2 view.nodes.length .value

def enumerated (xs : List V) : Bool :=
  match Indexed.collect ops 17 (source xs) with
  | none => false
  | some (vs,_) => decide (vs = xs)

def Enumerated (xs : List V) :=
  Arrays.literal (some realm.arrayProto) (xs.map some) = some (arrayOf xs) ∧
  ∃ t, Indexed.Collected ops (source xs) xs t

theorem enumeration {xs} (ok : enumerated xs = true) : Enumerated xs := by
  unfold enumerated at ok
  cases answer : Indexed.collect ops 17 (source xs) with
  | none => rw [answer] at ok;cases ok
  | some out =>
    obtain ⟨vs,t⟩ := out
    rw [answer] at ok
    have same : vs = xs := of_decide_eq_true ok
    cases same
    obtain ⟨done,small⟩ := Indexed.collected answer
    have bound : xs.length ≤ Arrays.maxLength :=
      Nat.le_trans (Nat.le_of_lt small) (by decide)
    refine ⟨?_,t,done⟩
    unfold Arrays.literal arrayOf
    simp only [List.length_map,ite_eq_left bound]

set_option exponentiation.threshold 4096 in
theorem ordinary : Enumerated refs := enumeration (by rfl')

end JsProof.Test262.DateTextBrand
