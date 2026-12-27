import Test262WithScopeStep

/-!
Relational execution, determinism and a finite evaluator. Increasing the
budget preserves every computed answer. A positive certificate needs a
terminal state reached by actual machine transitions.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.WithScope
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
theorem Machine.done_iff {m : Machine} :
    m.done = true ↔ m = ⟨m.state,[],.signal .normal⟩ := by
  constructor
  · intro h
    cases m with
    | mk s k c =>
      cases c with
      | run => cases h
      | signal e =>
        cases k <;> cases e <;> first | rfl | cases h
  · intro h
    exact (congrArg Machine.done h).trans rfl

theorem Step.active {m n} (next : Step m n) : m.done = false := by
  cases h : m.done with
  | false => rfl
  | true =>
    cases next with
    | byRule step =>
      rw [Machine.done_iff.mp h] at step
      cases step

theorem Step.unique {m a b} (one : Step m a) (two : Step m b) : a = b := by
  cases one with
  | byRule left =>
    cases two with
    | byRule right => exact Option.some.inj (left.symm.trans right)

theorem Ran.unique {m s t} (left : Ran m s) (right : Ran m t) : s = t := by
  induction left with
  | finished =>
    cases right with
    | finished => rfl
    | more step => cases step.active
  | more step _ ih =>
    cases right with
    | finished => cases step.active
    | more step' rest =>
      cases step.unique step'
      exact ih rest

theorem halted {m} (done : Machine.done m = true) : Ran m m.state := by
  have eq := Machine.done_iff.mp done
  exact Eq.mpr (congrArg (fun q => Ran q m.state) eq) (.finished _)

theorem execute_sound {n m s} (hit : execute n m = some s) : Ran m s := by
  induction n generalizing m with
  | zero =>
    rw [execute] at hit
    cases done : m.done <;> rw [done] at hit
    · cases hit
    · cases hit; exact halted done
  | succ n ih =>
    rw [execute] at hit
    cases done : m.done <;> rw [done] at hit
    · obtain ⟨q,h,hit⟩ := unpack hit
      exact .more (.byRule h) (ih hit)
    · cases hit; exact halted done

theorem execute_more {n m s} (hit : execute n m = some s) :
    execute (n+1) m = some s := by
  induction n generalizing m with
  | zero =>
    rw [execute] at hit
    change (if m.done then some m.state else do execute 0 (← step m)) = some s
    cases done : m.done <;> rw [done] at hit
    · cases hit
    · exact hit
  | succ n ih =>
    rw [execute] at hit ⊢
    cases done : m.done <;> rw [done] at hit
    · obtain ⟨q,h,hit⟩ := unpack hit
      exact repack h (ih hit)
    · exact hit

theorem ran_iff {m s} : Ran m s ↔ ∃ n, execute n m = some s := by
  constructor
  · intro h
    induction h with
    | finished => exact ⟨0,rfl⟩
    | more next _ ih =>
      obtain ⟨n,done⟩ := ih
      refine ⟨n+1,?_⟩
      rw [execute,next.active]
      cases next with
      | byRule h => exact repack h done
  · rintro ⟨_,hit⟩
    exact execute_sound hit
end JsProof.Test262.WithScope
