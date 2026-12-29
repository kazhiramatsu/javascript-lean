import ObjectTypedRangeBytes

/-!
The initial length clips argument positions. The post-conversion
witness supplies only a byte limit. The indices of live iterations
form a prefix even in the descending traversal. Iterations outside
that prefix neither inspect a byte nor alter the store.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Objects.TypedArrays.Ranges
open Values

open DataViews (Bytes Span pack_congr)
open Transfer (Octets octets Moved position lane)
open ArrayRange (Copy)

def live (c : Copy) (len : Nat) :=
  min c.count (min (len - c.source) (len - c.target))

def limit (v : View) (len : Nat) := v.offset + len*v.element.bytes

def active (v : View) (c : Copy) (len i : Nat) :=
  i < c.count*v.element.bytes ∧
  (position v c.source).start+i < limit v len ∧
  (position v c.target).start+i < limit v len

def copy (v : View) (c : Copy) (len : Nat) (h : Bytes) :=
  move (position v c.source) (position v c.target) (c.count*v.element.bytes)
    (live c len*v.element.bytes) h

theorem min_multiple (a b k : Nat) : min a b * k = min (a*k) (b*k) := by
  cases Nat.le_total a b with
  | inl le => rw [Nat.min_eq_left le,Nat.min_eq_left (Nat.mul_le_mul_right k le)]
  | inr le => rw [Nat.min_eq_right le,Nat.min_eq_right (Nat.mul_le_mul_right k le)]

theorem lt_both {k a b : Nat} : k < min a b ↔ k < a ∧ k < b :=
  ⟨fun le => ⟨Nat.lt_of_lt_of_le le (Nat.min_le_left _ _),
      Nat.lt_of_lt_of_le le (Nat.min_le_right _ _)⟩,fun h => Nat.le_min.mpr h⟩

theorem before_limit (v : View) (len a i : Nat) :
    i < (len-a)*v.element.bytes ↔ (position v a).start+i < limit v len := by
  change _ ↔ v.offset + a*v.element.bytes + i < v.offset + len*v.element.bytes
  rw [Nat.sub_mul,Nat.lt_sub_iff_add_lt,Nat.add_assoc,Nat.add_comm i]
  exact ⟨fun h => Nat.add_lt_add_left h _,fun h => Nat.lt_of_add_lt_add_left h⟩

theorem live_iff (v : View) (c : Copy) (len i : Nat) :
    i < live c len*v.element.bytes ↔ active v c len i := by
  rw [live,min_multiple,min_multiple,lt_both,lt_both,before_limit,before_limit]
  exact Iff.rfl

theorem copy_placed (v : View) (c : Copy) (len : Nat) (h : Bytes) :
    Placed (position v c.source) (position v c.target) h 0 (live c len*v.element.bytes)
      (copy v c len h) :=
  placement (Nat.mul_le_mul_right _ (Nat.min_le_left _ _))

theorem unclipped {n t s e : Nat} (valid : e ≤ n) :
    live (.make n t s e) n = (Copy.make n t s e).count := by
  apply Nat.min_eq_left
  exact Nat.le_min.mpr ⟨Nat.le_trans (Nat.min_le_left _ _) (Nat.sub_le_sub_right valid s),
    Nat.min_le_right _ _⟩

theorem live_bounds {c : Copy} {len i : Nat} (hit : i < live c len) :
    c.source+i < len ∧ c.target+i < len := by
  obtain ⟨_,known⟩ := lt_both.mp hit
  obtain ⟨s,t⟩ := lt_both.mp known
  rw [Nat.add_comm c.source,Nat.add_comm c.target]
  exact ⟨Nat.lt_sub_iff_add_lt.mp s,Nat.lt_sub_iff_add_lt.mp t⟩

end JsProof.Objects.TypedArrays.Ranges
