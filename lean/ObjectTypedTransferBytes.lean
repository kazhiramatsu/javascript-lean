import ObjectTypedTransferOrder
import ObjectBufferBytes

/-!
ECMA-262 2025 §23.2.3.26.1, steps 18–23. Bytes are addressed by
physical data block. Two views with the same block require an immutable
snapshot, including shared aliases. Other agents do not write these
blocks during this operation. Allocation of the snapshot succeeds.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Objects.TypedArrays.Transfer
open Values

open DataViews (Bytes Span)

structure Octets where
  block : ObjectId
  start : Nat
  deriving Repr, DecidableEq, Lean.ToExpr

def Octets.cell (a : Octets) (h : Bytes) (i : Nat) := h a.block (a.start+i)

def Octets.store (a : Octets) (h : Bytes) (i : Nat) (value : UInt8) : Bytes :=
  fun b p => if b = a.block ∧ p = a.start+i then value else h b p

/-- A frozen source is indexed from zero. Only bytes inside the
specified transfer are ever requested from this projection. -/
def frozen (src dst : Octets) (h : Bytes) : Option (Nat → UInt8) :=
  if src.block = dst.block then some (src.cell h) else none

def sourceByte (src : Octets) (saved : Option (Nat → UInt8)) (h : Bytes) (i : Nat) :=
  match saved with
  | some saved => saved i
  | none => src.cell h i

def octets (src dst : Octets) (h : Bytes) : Nat → Bytes
  | 0 => h
  | n+1 =>
    let t := octets src dst h n
    dst.store t n (sourceByte src (frozen src dst h) t n)

inductive Moved (src dst : Octets) (h : Bytes) : Nat → Bytes → Prop where
  | done : Moved src dst h 0 h
  | next : Moved src dst h n t →
      sourceByte src (frozen src dst h) t n = value →
      Moved src dst h (n+1) (dst.store t n value)

variable {src dst : Octets} {h t : Bytes} {i n : Nat}

theorem moved (src dst : Octets) (h : Bytes) (n : Nat) :
    Moved src dst h n (octets src dst h n) := by
  induction n with
  | zero => exact .done
  | succ _ ih => exact .next ih rfl

theorem Moved.exact (run : Moved src dst h n t) : t = octets src dst h n := by
  induction run with
  | done => rfl
  | next _ old ih => rw [← old,ih];rfl

theorem Moved.outside (run : Moved src dst h n t) {b p : Nat}
    (away : b ≠ dst.block ∨ p < dst.start ∨ dst.start+n ≤ p) :
    t b p = h b p := by
  induction run with
  | done => rfl
  | @next j _ _ _ _ ih =>
    have skip : ¬(b = dst.block ∧ p = dst.start+j) := by
      rintro ⟨rfl,rfl⟩
      rcases away with other|low|high
      · exact other rfl
      · exact Nat.not_lt_of_ge (Nat.le_add_right _ _) low
      · exact Nat.not_succ_le_self _ high
    rw [Octets.store,ite_eq_right skip]
    apply ih
    rcases away with other|low|high
    · exact .inl other
    · exact .inr (.inl low)
    · exact .inr (.inr (Nat.le_trans (Nat.le_succ _) high))

theorem Moved.next_read (run : Moved src dst h n t) (i : Nat) :
    sourceByte src (frozen src dst h) t i = src.cell h i := by
  by_cases same : src.block = dst.block
  · rw [frozen,ite_eq_left same];rfl
  rw [frozen,ite_eq_right same]
  exact run.outside (.inl same)

theorem Moved.inside (run : Moved src dst h n t) (hit : i < n) :
    dst.cell t i = src.cell h i := by
  induction run with
  | done => cases hit
  | @next j _ _ earlier old ih =>
    cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hit) with
    | inl same =>
      subst i
      rw [Octets.cell,Octets.store,ite_eq_left ⟨rfl,rfl⟩,← old]
      exact earlier.next_read j
    | inr lt =>
      have diff : dst.start+i ≠ dst.start+j := Nat.ne_of_lt (Nat.add_lt_add_left lt _)
      rw [Octets.cell,Octets.store,ite_eq_right (fun h => diff h.2)]
      exact ih lt

theorem Moved.word (run : Moved src dst h n t) (le : Bool) {offset width : Nat}
    (fits : offset+width ≤ n) :
    DataViews.pack (t dst.block) le (dst.start+offset) width =
      DataViews.pack (h src.block) le (src.start+offset) width := by
  induction width generalizing offset with
  | zero => rfl
  | succ w ih =>
    have inside : offset < n := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.succ_pos _)) fits
    have copy : t dst.block (dst.start+offset) = h src.block (src.start+offset) := run.inside inside
    have later : offset+1+w ≤ n := by
      rw [Nat.add_assoc,Nat.add_comm 1 w]
      exact fits
    rw [DataViews.pack,DataViews.pack,copy,Nat.add_assoc dst.start,
      Nat.add_assoc src.start,ih later]

end JsProof.Objects.TypedArrays.Transfer
