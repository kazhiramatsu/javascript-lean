import ObjectTemporalYearRule

/-!
Connect the independent arithmetic for a year's first day to its month
partition and to the leap flag. These identities hold beyond the admitted
provider range and are independent of all per-script expectation arrays.
-/
set_option backward.match.sparseCases false
namespace JsProof.Objects.Temporal.CalendarYear

theorem annual (n y : Int) : n*(y+1) - n*y = n := by
  rw [Int.mul_add,Int.mul_one,straight]

theorem span (p : Pattern) (y : Int) :
    p.start (y+1) - p.start y = ↑(p.length (p.extra y)) := by
  cases p
  · rw [Pattern.start, Pattern.start, gregorian]
    cases e : leap y <;> simp [Pattern.length,Pattern.extra,e]
  · rw [Pattern.start, Pattern.start, add_delta, Int.sub_self, Int.add_zero, gregorian]
    cases e : leap y <;> simp [Pattern.length,Pattern.extra,e]
  · rw [Pattern.start, Pattern.start, add_delta, annual, alexandrian]
    by_cases e : y % 4 = 3 <;> simp [Pattern.length,Pattern.extra,e]
  · rw [Pattern.start, Pattern.start, add_delta, annual, tabular]
    by_cases e : (14+11*y) % 30 < 11 <;> simp [Pattern.length,Pattern.extra,e]
  · rw [Pattern.start, Pattern.start, add_delta, annual, persian]
    by_cases e : (25*y+11) % 33 < 8 <;> simp [Pattern.length,Pattern.extra,e]

theorem index_next (c : Calendar) (y : Nat) :
    c.index ↑(y+1) = c.index ↑y + 1 := by
  cases c <;> simp [Calendar.index]
  all_goals first | exact (shift ..).symm | exact Int.add_right_comm ..

theorem next (c : Calendar) (y : Nat) :
    c.first (y+1) = c.first y + ↑(c.days y) := by
  unfold Calendar.first Calendar.days Calendar.isLeap
  rw [index_next]
  exact Int.sub_eq_iff_eq_add'.mp (span c.pattern (c.index ↑y))

end JsProof.Objects.Temporal.CalendarYear
