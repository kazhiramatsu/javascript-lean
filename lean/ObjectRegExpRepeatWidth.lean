import ObjectRegExpCompile

/-! ECMA-262 (2025) §22.2.2.3.1. A repeated nullable body may
return at the starting index, but once the minimum is zero its
continuation only accepts a strictly later position. A body that
always consumes cannot meet a minimum larger than the input. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpCore
variable {r : Repeat} {x y z : Cursor} {k : Continue} {hi : Option Nat}

theorem Repeat.progress (forward : Forward r.body)
    (ok : r.step r.run 0 hi x k = some z) :
    ∃ y, Before x y ∧ x.index < y.index ∧ y.rest.length < x.rest.length ∧
      r.run 0 (decrease hi) y k = some z := by
  rw [step] at ok
  obtain ⟨a,moved,done⟩ := forward.success _ _ z ok
  split at done
  next => cases done
  next changed =>
    have before := (Before.clear x r.slots).trans moved
    have diff : a.index ≠ x.index := fun same => changed ⟨rfl,same⟩
    exact ⟨a,before,Nat.lt_of_le_of_ne before.bounded.1 (Ne.symm diff),before.shorter diff,done⟩

theorem Repeat.stopped_or_progress (forward : Forward r.body)
    (ok : r.run 0 hi x k = some z) :
    k x = some z ∨ ∃ y, Before x y ∧ x.index < y.index ∧ y.rest.length < x.rest.length ∧
      r.run 0 (decrease hi) y k = some z := by
  by_cases limit : hi = some 0
  · rw [r.equation forward,frame,ite_eq_left limit] at ok
    exact .inl ok
  cases greed : r.greedy with
  | true =>
    rw [r.greedy_branch forward limit greed] at ok
    cases step : r.step r.run 0 hi x k with
    | none => rw [step] at ok;exact .inl ok
    | some v => rw [step] at ok;cases ok;exact .inr (r.progress forward step)
  | false =>
    rw [r.lazy_branch forward limit greed] at ok
    cases next : k x with
    | none => rw [next] at ok;exact .inr (r.progress forward ok)
    | some v => rw [next] at ok;cases ok;exact .inl rfl

def Consumes (m : Matcher) : Prop :=
  ∀ x k z, m x k = some z →
    ∃ y, Before x y ∧ x.index < y.index ∧ k y = some z

theorem character_consumes (test : Nat → Bool) : Consumes (character test) := by
  intro x k z ok
  rw [character] at ok
  split at ok
  next => cases ok
  next eq =>
    split at ok
    · exact ⟨_,one_unit eq,Nat.lt_succ_self _,ok⟩
    · cases ok

def Limit (lo : Nat) : Option Nat → Prop
  | none => True
  | some n => lo ≤ n

theorem Repeat.too_short (forward : Forward r.body) (uses : Consumes r.body)
    (range : Limit lo hi) (short : x.rest.length < lo) :
    r.run lo hi x k = none := by
  induction lo generalizing hi x with
  | zero => exact False.elim (Nat.not_lt_zero _ short)
  | succ lo ih =>
    have bound : hi ≠ some 0 := by
      intro eq;subst hi;exact Nat.not_succ_le_zero _ range
    have next : Limit lo (decrease hi) := by
      cases hi with
      | none => trivial
      | some n => exact Nat.le_sub_one_of_lt range
    rw [r.equation forward,frame,ite_eq_right bound,ite_eq_left (Nat.succ_ne_zero _)]
    cases step : r.step r.run (lo+1) hi x k with
    | none => rfl
    | some v =>
      rw [Repeat.step] at step
      obtain ⟨a,moved,diff,done⟩ := uses _ _ v step
      rw [ite_eq_right (fun eq => Nat.succ_ne_zero _ eq.1)] at done
      have less := moved.shorter (Nat.ne_of_gt diff)
      have small : a.rest.length < lo :=
        Nat.lt_of_lt_of_le less (Nat.le_of_lt_succ short)
      have stop := ih next small
      change r.run lo (decrease hi) a k = some v at done
      rw [stop] at done
      cases done

end JsProof.Objects.RegExpCore
