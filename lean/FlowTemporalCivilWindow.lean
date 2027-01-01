import FlowTemporalCivilIndex

/-!
A valid rounding window forces the integer estimate to be either
its lower index or the next one. The direction-sensitive correction
selects exactly that lower index, including the case of an exact hit.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalCivilOrder
open Objects Objects.Temporal Rounding
variable {a b : Civil} {d e : Date} {y z : Int} {m n : Nat}

variable {width q : Int} {back : Bool} {origin : Civil}

def delta (back : Bool) (o a : Civil) := orient back (a.index - o.index)

theorem monotone (ha : Good a) (hb : Good b) (dist : 0 ≤ gap back a b) :
    delta back origin a ≤ delta back origin b := by
  cases back with
  | false =>
    exact Int.sub_le_sub_right (epoch_index ha hb (Int.sub_nonneg.mp dist)) _
  | true =>
    change 0 ≤ -(b.epoch - a.epoch) at dist
    rw [Int.neg_sub] at dist
    exact Int.neg_le_neg (Int.sub_le_sub_right (epoch_index hb ha (Int.sub_nonneg.mp dist)) _)

theorem reverse_strict (pos : 0 < gap back a b) : gap back b a < 0 := by
  cases back with
  | false => exact Int.sub_neg_of_lt (Int.sub_pos.mp pos)
  | true =>
    change 0 < -(b.epoch - a.epoch) at pos
    change -(a.epoch - b.epoch) < 0
    rw [Int.neg_sub] at pos ⊢
    exact Int.sub_neg_of_lt (Int.sub_pos.mp pos)

theorem multiple (shift : Shift a width (orient back q) b) :
    delta back a b = q * width := by
  rw [delta,shift.index,Int.add_comm a.index,Int.add_sub_cancel,Int.mul_comm q]
  cases back with
  | false => rfl
  | true =>
    change -(width * -q) = width * q
    rw [Int.mul_neg,Int.neg_neg]

theorem estimate (hb : Good b) (valid : Window a b width back q) :
    q ≤ delta back a b / width ∧ delta back a b / width ≤ q+1 := by
  have pos : 0 < width := by rcases valid.widthOK with eq | eq <;> rw [eq] <;> decide
  have lower := monotone (origin := a) (Good.valid valid.near.valid) hb valid.lower
  have upper := monotone (origin := a) hb (Good.valid valid.far.valid) (Int.le_of_lt valid.upper)
  rw [multiple valid.near] at lower
  rw [multiple valid.far] at upper
  exact ⟨Int.le_ediv_of_mul_le pos lower,Int.ediv_le_of_le_mul pos upper⟩

theorem proposed (hb : Good b) (valid : Window a b width back q) :
    proposeIndex a b width back = q := by
  obtain ⟨lo,hi⟩ := estimate hb valid
  change (if gap back (edge a width back (delta back a b / width)) b < 0
    then delta back a b / width - 1 else delta back a b / width) = q
  rcases lt_or_equal lo with lt | eq
  · rw [Int.le_antisymm hi (Int.add_one_le_of_lt lt),
        ite_eq_left (reverse_strict valid.upper),Int.add_sub_cancel]
  · rw [← eq,ite_eq_right (Int.not_lt.mpr valid.lower)]

theorem covered (valid : Window a b width back q) : enclosed a b width back q = true := by
  simp only [enclosed,suitable,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨⟨⟨⟨valid.widthOK,valid.starts⟩,valid.near.index,valid.near.valid⟩,
    valid.far.index,valid.far.valid⟩,valid.lower⟩,valid.upper⟩

theorem relative_iff {m : Mode} {amount : Int} (hb : Good b) :
    calendar m a b width = some amount ↔ Relative m a b width amount := by
  refine ⟨relative,?_⟩
  intro hit
  obtain ⟨_,n,rfl,win,rfl⟩ := hit.direction
  unfold calendar
  dsimp only
  rw [proposed hb win,covered win,ite_eq_left rfl]

end JsProof.Test262.TemporalCivilOrder
