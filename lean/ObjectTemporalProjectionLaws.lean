import ObjectTemporalProjection

/-!
Numeric observations are exact when the accessor produces an integer
in the accepted range. The clock decomposition has a nonnegative
remainder for instants on either side of the epoch.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 22000
set_option exponentiation.threshold 4096
namespace JsProof.Objects.Temporal.Projection
open Values (Text Number)

def Scalar.Exact : Scalar → Prop
  | .integer n =>
    (Number.ofInt n).finiteUnits = some (decide (n < 0),n.natAbs*2^1074)
  | _ => True

theorem Scalar.exact {x : Scalar} (h : x.safe = true) : x.Exact := by
  cases x with
  | integer z => exact Number.int_exact (of_decide_eq_true h)
  | _ => trivial

theorem firstSign_zero (xs : List Int) :
    firstSign xs = 0 ↔ ∀ z, z ∈ xs → z = 0 := by
  induction xs with
  | nil => exact ⟨fun _ _ m => (by cases m),fun _ => rfl⟩
  | cons z xs ih =>
    rw [firstSign]
    split
    · rename_i neg
      exact ⟨fun eq => (by cases eq),fun all => False.elim ((Int.ne_of_lt neg) (all z (.head xs)))⟩
    split
    · rename_i pos
      exact ⟨fun eq => (by cases eq),fun all => False.elim ((Int.ne_of_gt pos) (all z (.head xs)))⟩
    rename_i n p
    have zero := Int.le_antisymm (Int.le_of_not_gt p) (Int.le_of_not_gt n)
    rw [ih]
    constructor
    · intro h a m
      cases m with
      | head => exact zero
      | tail _ t => exact h a t
    · exact fun h a m => h a (.tail z m)

theorem blank_iff (d : Duration) :
    duration d "blank" = some (.flag true) ↔ ∀ z, z ∈ d.fields → z = 0 := by
  change some (Scalar.flag (decide (firstSign d.fields = 0))) = _ ↔ _
  rw [← firstSign_zero]
  constructor
  · intro eq
    injection eq with h
    injection h with he
    exact of_decide_eq_true he
  · intro h
    rw [decide_eq_true h]

theorem milliseconds (ns : Int) :
    ns = 1000000 * Now.millis ns + ns % 1000000 ∧
    0 ≤ ns % 1000000 ∧ ns % 1000000 < 1000000 := by
  refine ⟨?_,Int.emod_nonneg _ (by decide),Int.emod_lt_of_pos _ (by decide)⟩
  rw [Now.millis,Int.add_comm,Int.emod_add_mul_ediv]

theorem weekday_bounds (d : Date) : 1 ≤ weekday d ∧ weekday d ≤ 7 := by
  have nn := Int.emod_nonneg (d.epochDays+3) (by decide : (7:Int) ≠ 0)
  have lt := Int.emod_lt_of_pos (d.epochDays+3) (by decide : (0:Int) < 7)
  exact ⟨Int.add_le_add_right nn 1,lt⟩

theorem adjacent (d : Date) : (isoWeek d).1 = d.year - 1 ∨
    (isoWeek d).1 = d.year ∨ (isoWeek d).1 = d.year + 1 := by
  unfold isoWeek
  dsimp only
  split
  · exact .inl rfl
  split
  · exact .inr (.inr rfl)
  · exact .inr (.inl rfl)

end JsProof.Objects.Temporal.Projection
