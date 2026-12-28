import Test262JumpGroupStep

/-!
For any nonempty bound and any member of the selected label set, the final index and count coincide with the bound, with exactly n+1 test/dispatch steps. The separate zero-bound do case still increments once.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.JumpGroup
open Values (Text)
open TryLoop (Trace Step)

theorem repeat_trace {target ls} (hit : target ∈ ls) (msg : Text)
    (s : State) (form : Form) {n : Nat} (fits : n ≤ 2^53)
    (distance k : Nat) (endAt : k+distance = n)
    (pre : Bool) (positive : pre = false → 0 < distance) (prior : Atom) :
    ∃ v, Trace (numeric form target msg n ls) (distance+1) pre prior (atIndex s k)
      (.normal (some v),atIndex s n) := by
  induction distance generalizing k pre prior with
  | zero =>
    have yes : pre = true := by
      cases pre with
      | false => exact False.elim (Nat.lt_irrefl _ (positive rfl))
      | true => rfl
    cases (show k = n from endAt)
    subst pre
    refine ⟨prior,.done (.stopped ?_)⟩
    change test .i n (atIndex s n) = _
    rw [test_at fits (Nat.le_refl _),decide_eq_false (Nat.lt_irrefl _)]
  | succ d ih =>
    have inLoop : k < n := by rw [← endAt];exact Nat.lt_add_of_pos_right (Nat.succ_pos _)
    have next : k+1+d = n := by rw [Nat.add_assoc,Nat.add_comm 1 d];exact endAt
    obtain ⟨v,rest⟩ := ih _ next true (by intro bad;cases bad) (.number k)
    exact ⟨v,.more (single_step hit msg s form pre prior inLoop fits) rest⟩

theorem exact_count {target ls} (hit : target ∈ ls) (msg : Text)
    (s : State) (form : Form) {n : Nat} (fits : n ≤ 2^53) (positive : 0 < n) :
    ∃ v, (Numeric.direct form target msg).action n ls {s with count := 0} =
      some (.normal (some v),atIndex s n) ∧
      ∀ fuel, (numeric form target msg n ls).run fuel form.first .undef (atIndex s 0) =
        if n+1 ≤ fuel then some (.normal (some v),atIndex s n) else none := by
  obtain ⟨v,trace⟩ := repeat_trace hit msg s form fits n 0 (Nat.zero_add n)
    form.first (fun _ => positive) .undef
  have budget : n+1 ≤ (Numeric.direct form target msg).fuel n := by
    cases n with
    | zero => exact False.elim (Nat.lt_irrefl _ positive)
    | succ k => cases form <;> exact Nat.le_refl _
  exact ⟨v,numeric_iff.mpr ⟨_,_,budget,trace,normal ls _⟩,trace.exact⟩

theorem do_once {target ls} (hit : target ∈ ls) (msg : Text) (s : State) :
    (Numeric.direct .post target msg).action 0 ls {s with count := 0} =
      some (.normal (some (.number 0)),atIndex s 1) := by
  have small : (0:Nat) < 2^53 := by decide
  have acted := TryLoop.routed (ls := ls) (before_count (s := s) target msg small)
  rw [TryLoop.route,ite_eq_left (TryLoop.receives_iff.mpr hit)] at acted
  refine numeric_iff.mpr ⟨.normal (some (.number 0)),2,Nat.le_refl _,
    .more (x := .number 0) (t := atIndex s 1)
      (.more rfl acted rfl rfl) (.done (.stopped ?_)),normal ls _⟩
  change test .i 0 (atIndex s 1) = some false
  rfl

end JsProof.Test262.JumpGroup
