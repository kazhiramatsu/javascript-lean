import Test262Edit

/-! Bound the largest single kernel reduction by checking a midpoint
heap. The supplied heap is entirely determined by the first half and
binds the start of the remaining execution, including logs and aliases. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262

deriving instance Lean.ToExpr for ArrayScripts.State
deriving instance Lean.ToExpr for SearchEffects.State

namespace EditScripts

theorem execute_append (h : Realm) (xs ys : List Statement) :
    execute h (xs ++ ys) = (execute h xs).bind fun t => execute t ys := by
  induction xs generalizing h with
  | nil => rfl
  | cons x xs ih =>
    rw [List.cons_append,execute,execute]
    cases hit : step h x with
    | none => rfl
    | some t => exact ih t

def before (xs : List Statement) := xs.take (xs.length / 2)
def after (xs : List Statement) := xs.drop (xs.length / 2)

theorem checked_parts {xs : List Statement} {mid : Realm}
    (witness : (xs.any invokes && xs.any asserts) = true)
    (first : execute initial (before xs) = some mid)
    (second : (execute mid (after xs)).isSome = true) : check xs = true := by
  have joined : execute initial xs = execute mid (after xs) := by
    have a := execute_append initial (before xs) (after xs)
    rw [first] at a
    unfold before after at a
    rw [List.take_append_drop] at a
    exact a
  unfold check
  rw [joined,second,witness]
  rfl

theorem checked_parts_iff (xs : List Statement) :
    check xs = true ↔
      (xs.any invokes && xs.any asserts) = true ∧
      ∃ mid, execute initial (before xs) = some mid ∧
        (execute mid (after xs)).isSome = true := by
  constructor
  · intro ok
    rw [check,Bool.and_eq_true] at ok
    obtain ⟨seen,done⟩ := ok
    refine ⟨seen,?_⟩
    have joined := execute_append initial (before xs) (after xs)
    have splitAt : before xs ++ after xs = xs := List.take_append_drop _ _
    rw [splitAt] at joined
    rw [joined] at done
    cases h : execute initial (before xs) with
    | none => rw [h] at done; cases done
    | some mid => rw [h] at done; exact ⟨mid,rfl,done⟩
  · rintro ⟨seen,mid,first,second⟩
    exact checked_parts seen first second

theorem unique_mid {xs : List Statement} {h t : Realm}
    (one : execute initial (before xs) = some h)
    (two : execute initial (before xs) = some t) : h = t :=
  Option.some.inj (one.symm.trans two)

end EditScripts
end JsProof.Test262
