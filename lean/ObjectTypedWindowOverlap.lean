import ObjectTypedRangeBytes

/-!
ECMA-262 2025 §23.2.3.27. Same-kind slice reads and then writes
each byte in increasing address order. A custom species constructor
can return a view starting one element after the source. In that case,
each written element is the first source element, for all widths,
contents, byte orders and transfer lengths.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Objects.TypedArrays.Window

open DataViews (Bytes)
open Ranges (ascending step)
open Transfer (Octets)

inductive Forward (src dst : Octets) (h : Bytes) : Nat → Bytes → Prop where
  | done : Forward src dst h 0 h
  | next : Forward src dst h n t → src.cell t n = v →
      Forward src dst h (n+1) (dst.store t n v)

variable {src dst : Octets} {h t : Bytes} {n i j k : Nat}

theorem forward (src dst : Octets) (h : Bytes) (n : Nat) :
    Forward src dst h n (ascending src dst h n) := by
  induction n with
  | zero => exact .done
  | succ n ih => exact .next ih rfl

theorem Forward.unique (run : Forward src dst h n t) : t = ascending src dst h n := by
  induction run with
  | done => rfl
  | next _ same ih => rw [← same,ih];rfl

theorem Forward.outside (run : Forward src dst h n t) {b p : Nat}
    (apart : b ≠ dst.block ∨ p < dst.start ∨ dst.start + n ≤ p) :
    t b p = h b p := by
  induction run with
  | done => rfl
  | @next j _ _ _ _ ih =>
    have away : ¬(b = dst.block ∧ p = dst.start+j) := by
      rintro ⟨eq,pos⟩
      rcases apart with other | before | later
      · exact other eq
      · rw [pos] at before
        exact Nat.not_lt_of_ge (Nat.le_add_right _ _) before
      · rw [pos,Nat.add_succ] at later
        exact Nat.not_succ_le_self _ later
    rw [Octets.store,ite_eq_right away]
    apply ih
    rcases apart with other | before | later
    · exact .inl other
    · exact .inr (.inl before)
    · exact .inr (.inr (Nat.le_trans (Nat.le_succ _) later))

theorem Forward.atWrite (run : Forward src dst h n t) (hit : i < n) :
    dst.cell t i = src.cell (ascending src dst h i) i := by
  induction run with
  | done => cases hit
  | @next j u v prior value ih =>
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hit) with
    | inl less =>
      have pos : ¬ (dst.block = dst.block ∧ dst.start + i = dst.start + j) :=
        fun pair => Nat.ne_of_lt less (Nat.add_left_cancel pair.2)
      rw [Octets.cell,Octets.store,ite_eq_right pos]
      exact ih less
    | inr eq =>
      subst i
      rw [Octets.cell,Octets.store,ite_eq_left ⟨rfl,rfl⟩,← value,prior.unique]

theorem Forward.periodic (run : Forward src dst h n t)
    (same : dst.block = src.block) (offset : dst.start = src.start+k)
    (within : j < k) (hit : i*k+j < n) :
    dst.cell t (i*k+j) = src.cell h j := by
  induction i generalizing t n with
  | zero =>
    rw [Nat.zero_mul,Nat.zero_add] at hit ⊢
    rw [run.atWrite hit]
    exact (forward src dst h j).outside (.inr (.inl (by
      rw [offset];exact Nat.add_lt_add_left within _)))
  | succ i ih =>
    rw [run.atWrite hit]
    have stepBack : (i+1)*k+j = k+(i*k+j) := by
      rw [Nat.succ_mul,Nat.add_comm (i*k),Nat.add_assoc]
    have earlier : i*k+j < (i+1)*k+j := by
      rw [stepBack]
      exact Nat.lt_add_of_pos_left (Nat.lt_of_le_of_lt (Nat.zero_le _) within)
    have old := ih (forward src dst h ((i+1)*k+j)) earlier
    rw [← old,Octets.cell,Octets.cell,same,offset,stepBack,Nat.add_assoc src.start k]

open DataViews (pack pack_congr)

def OctetWord (a : Octets) (width : Nat) (le : Bool) (i : Nat) (store : Bytes) :=
  pack (store a.block) le (a.start+i*width) width

theorem bytewise {r s : Nat → UInt8} {x y width : Nat} (le : Bool)
    (same : ∀ j, j < width → r (x+j) = s (y+j)) :
    pack r le x width = pack s le y width := by
  induction width generalizing x y with
  | zero => rfl
  | succ w ih =>
    have head : r x = s y := same 0 (Nat.succ_pos _)
    have tail : ∀ j, j < w → r (x+1+j) = s (y+1+j) := by
      intro j lt
      rw [Nat.add_assoc,Nat.add_assoc,Nat.add_comm 1 j]
      exact same (j+1) (Nat.succ_lt_succ lt)
    rw [pack,pack,head,ih tail]

theorem Forward.repeated (run : Forward src dst h (n*k) t)
    (same : dst.block = src.block) (offset : dst.start = src.start+k)
    (hit : i < n) (le : Bool) :
    OctetWord dst k le i t = OctetWord src k le 0 h := by
  unfold OctetWord
  rw [Nat.zero_mul,Nat.add_zero]
  apply bytewise
  intro m less
  rw [Nat.add_assoc]
  have span : i*k+m < n*k := by
    apply Nat.lt_of_lt_of_le (Nat.add_lt_add_left less _)
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ hit
  exact run.periodic same offset less span

theorem Forward.suffix (run : Forward src dst h (n*k) t) (late : n ≤ i) (le : Bool) :
    OctetWord dst k le i t = OctetWord dst k le i h := by
  apply pack_congr
  intro m _
  exact run.outside (.inr (.inr (Nat.le_trans
    (Nat.add_le_add_left (Nat.mul_le_mul_right k late) _) (Nat.le_add_right _ _))))

end JsProof.Objects.TypedArrays.Window
