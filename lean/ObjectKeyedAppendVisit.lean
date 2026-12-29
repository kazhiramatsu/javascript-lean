import ObjectKeyedVisit

/-!
Any number of appended physical slots become visible after a yield,
including holes. Completion cannot be reversed even by replacing the
entire backing table. No bound on the input table size is needed.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Objects.Keyed

variable {xs : Table} {c : Cursor} {i : Nat} {e : Entry}

theorem elements_append (xs ys : Table) :
    elements (xs ++ ys) = elements xs ++ elements ys := by
  induction xs with
  | nil => rfl
  | cons cell rest ih =>
    cases cell with
    | none => exact ih
    | some _ => exact congrArg (List.cons _) ih

private theorem suffix (extra : Table) (inBounds : i ≤ xs.length) :
    (xs ++ extra).drop i = xs.drop i ++ extra := by
  induction xs generalizing i with
  | nil =>
    cases i with
    | zero => rfl
    | succ => cases inBounds
  | cons _ xs ih =>
    cases i with
    | zero => rfl
    | succ j => exact ih (Nat.le_of_succ_le_succ inBounds)

theorem Advanced.after_yield (hit : Advanced xs c (.yield e i)) (extra : Table) :
    Visits (xs ++ extra) (.openAt i) (remaining xs (.openAt i) ++ elements extra) := by
  cases c with
  | closed => cases hit
  | openAt j =>
    apply visits_iff.mpr
    rw [remaining,remaining,suffix extra hit.progress.2.1,elements_append]

theorem Advanced.after_done (hit : Advanced xs c .done) (replacement : Table) :
    Visits replacement (advance xs c).cursor [] :=
  .stop (exhausted_stays hit _)

end JsProof.Objects.Keyed
