import Test262DynamicOptionResult

/-!
Require an outcome at every allocated id, including the ignored promises created by Promise.all's per-element calls. Handled rejections stay rejected. No successful check can leave a pending capability behind.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DynamicOption.Fault
open AsyncGeneratorBrand (Tasks Job)

def settled (s : Tasks) : Nat → Bool
  | 0 => true
  | n+1 =>
    match s.lookup n with
    | some (.settled _) => settled s n
    | _ => false

theorem settled_iff (s : Tasks) (n : Nat) :
    settled s n = true ↔ ∀ i, i < n → ∃ answer, s.lookup i = some (.settled answer) := by
  induction n with
  | zero => exact ⟨fun _ i lt => False.elim (Nat.not_lt_zero i lt),fun _ => rfl⟩
  | succ n ih =>
    constructor
    · intro ok
      rw [settled] at ok
      cases h : s.lookup n with
      | none => rw [h] at ok; cases ok
      | some p =>
        rw [h] at ok
        cases p with
        | pending => cases ok
        | settled answer =>
          intro i lt
          rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ lt) with rfl | before
          · exact ⟨answer,h⟩
          · exact ih.mp ok i before
    · intro h
      obtain ⟨_,eq⟩ := h n (Nat.lt_succ_self n)
      rw [settled,eq]
      exact ih.mpr fun i lt => h i (Nat.lt_succ_of_lt lt)

structure Accounted (p : Program) (s : World) (js : List Job) (t : World) : Prop
    extends Completed p s js t where
  settled : ∀ i, i < t.tasks.fresh → ∃ answer, t.tasks.lookup i = some (.settled answer)

def Program.allDone (p : Program) : Bool :=
  (p.driver.run p.jobs.length).any (fun t => decide (p.driver.valid t) &&
    Fault.settled t.tasks t.tasks.fresh)

theorem Program.allDone_iff (p : Program) :
    p.allDone = true ↔ ∃ s js t, Accounted p s js t := by
  constructor
  · intro ok
    unfold Program.allDone at ok
    cases done : p.driver.run p.jobs.length with
    | none => rw [done] at ok; cases ok
    | some t =>
      rw [done,Option.any_some,Bool.and_eq_true] at ok
      obtain ⟨s,js,start,steps,_⟩ := p.driver.sound done
      exact ⟨s,js,t,completed ⟨start,steps,of_decide_eq_true ok.1⟩,(settled_iff _ _).mp ok.2⟩
  · rintro ⟨s,js,t,h⟩
    have replay := (h.minimum _).mpr (Nat.le_refl _)
    rw [allDone,replay,Option.any_some,Bool.and_eq_true]
    exact ⟨decide_eq_true h.run.accepted,(settled_iff _ _).mpr h.settled⟩

end JsProof.Test262.DynamicOption.Fault
