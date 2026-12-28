import ObjectArrayFlatInvoke
import ObjectArraySearchSparse

/-!
Checked gaps for FlattenIntoArray. The current heap must prove ordinary
absence at every level of the prototype chain. This restriction excludes
proxy has traps and integer-indexed exotic receivers.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Objects.ArrayFlat.Gap
open Values

open ArrayCallback.Gap (Span clear)
open ArraySearch.Gap (Plain)
variable {S : Type}

def span (lo hi len : Nat) : Span := ⟨lo,hi,len,false⟩

def skipped (h : Heap S) (src lo hi len : Nat) :=
  decide (lo ≤ hi ∧ hi ≤ len ∧ len ≤ Arrays.maxLength) &&
    (decide (lo = hi) || clear (span lo hi len) h src h.nodes.length)

variable {base : ArraySearch.Ops S} {visit : Place S} {src lo hi n i pos : Nat} {h : Heap S}

theorem absent (plain : Plain base) (free : skipped h src lo hi n = true)
    (lower : lo ≤ i) (upper : i < hi) :
    ArraySearch.probe base .indexOf h src i = some (.normal none,h) := by
  obtain ⟨calls,box,convert,rfl⟩ := plain
  obtain ⟨bound,empty⟩ := Bool.and_eq_true_iff.mp free
  obtain ⟨_,enough,small⟩ := of_decide_eq_true bound
  have clearRange : clear (span lo hi n) h src h.nodes.length = true := by
    have ne : decide (lo = hi) = false := decide_eq_false (Nat.ne_of_lt (Nat.lt_of_le_of_lt lower upper))
    rw [ne,Bool.false_or] at empty
    exact empty
  have inside : (span lo hi n).outside (Assign.indexKey i) ≠ true := by
    have lt := Nat.lt_of_lt_of_le upper enough
    rw [Span.outside,Arrays.indexKey_parses (Nat.lt_of_lt_of_le lt small)]
    dsimp only
    intro yes
    rcases of_decide_eq_true yes with late | before | after
    · exact Nat.not_le_of_lt lt late
    · exact Nat.not_lt_of_le lower before
    · exact Nat.not_le_of_lt upper after
  have found := (ArrayCallback.Gap.missing clearRange inside).run
  apply ArraySearch.missing (by intro bad;cases bad)
  change (search h src _ h.nodes.length).map _ = _
  rw [found]
  rfl

theorem succ_width (lt : i < n) : n-i = (n-(i+1))+1 := by
  rw [Nat.sub_succ]
  exact (Nat.succ_pred_eq_of_pos (Nat.sub_pos_of_lt lt)).symm

theorem bridge (ordered : lo ≤ hi) (limit : hi ≤ n)
    (empty : ∀ i, lo ≤ i → i < hi →
      ArraySearch.probe base .indexOf h src i = some (.normal none,h)) :
    walk base visit src h pos lo (n-lo) = walk base visit src h pos hi (n-hi) := by
  induction hi with
  | zero =>
    have eq := Nat.eq_zero_of_le_zero ordered
    rw [eq]
  | succ hi ih =>
    rcases Nat.eq_or_lt_of_le ordered with eq|lt
    · rw [eq]
    · have small := Nat.le_of_lt_succ lt
      rw [ih small (Nat.le_of_lt limit) (fun i a b => empty i a (Nat.lt_succ_of_lt b)),
        succ_width (show hi < n from limit),walk,Outcome.after,empty hi small (Nat.lt_succ_self hi)]
      rfl

theorem restore (plain : Plain base) (free : skipped h src lo hi n = true) :
    walk base visit src h pos lo (n-lo) = walk base visit src h pos hi (n-hi) := by
  obtain ⟨start,stop,_⟩ := of_decide_eq_true (Bool.and_eq_true_iff.mp free).1
  exact bridge start stop (fun _ => absent plain free)

end JsProof.Objects.ArrayFlat.Gap
