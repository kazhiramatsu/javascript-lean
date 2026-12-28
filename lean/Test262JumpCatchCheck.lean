import Test262JumpCatchCost

/-!
An exact symbolic count implements the check without unfolding potentially 2^53 iterations in a certificate. The bound is proved tight. The mismatch case records the actual counter and the fresh harness exception.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.JumpCatch
open GeneratorMeta (V num strict)
variable {p : Program}

def verification (p : Program) (s : State) : TryFlow.Outcome State V :=
  if strict (num s.x) (num p.expected) then (.normal (some .undef),s)
  else (.thrown (.object 0),s)

def scriptRun (p : Program) (budget : Nat) : Option (TryFlow.Outcome State V) := do
  let (answer,t) ← invoke p budget {}
  match answer with
  | .ok _ => pure (verification p t)
  | .error e => pure (.thrown e,t)

theorem observed_limit (hi : p.limit ≤ 2^53) : ticks p ≤ 2^53 := by
  unfold ticks
  cases p.continuing
  · exact (by decide : 1 ≤ 2^53)
  · exact hi

theorem actual {t} (hi : p.limit ≤ 2^53) (want : p.expected ≤ 2^53)
    (cost : Call p (ticks p) {} t) (done : Final p t) :
    scriptRun p (ticks p) =
      some (if ticks p = p.expected then (.normal (some .undef),t)
        else (.thrown (.object 0),t)) := by
  rw [scriptRun,cost.exact,ite_eq_left (Nat.le_refl _)]
  change some (verification p t) = _
  unfold verification
  rw [done.1]
  by_cases eq : ticks p = p.expected
  · rw [ite_eq_left eq,ite_eq_left ((equal_iff (observed_limit hi) want).mpr eq)]
  · rw [ite_eq_right eq,ite_eq_right (fun h =>
      eq ((equal_iff (observed_limit hi) want).mp h))]

def check (p : Program) : Bool :=
  decide (2 ≤ p.limit) && (decide (p.limit ≤ 2^53) &&
    (decide (p.expected ≤ 2^53) && decide (ticks p = p.expected)))

def Observed (p : Program) : Prop :=
  2 ≤ p.limit ∧ p.limit ≤ 2^53 ∧ p.expected ≤ 2^53 ∧
    ∃ t, Call p (ticks p) {} t ∧ Final p t ∧
      scriptRun p (ticks p) = some (.normal (some .undef),t) ∧
      ∀ fuel, invoke p fuel {} = if ticks p ≤ fuel then some (.ok .undef,t) else none

theorem check_iff : check p = true ↔ Observed p := by
  unfold check
  rw [Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,
      decide_eq_true_eq,decide_eq_true_eq,decide_eq_true_eq]
  constructor
  · rintro ⟨lo,hi,want,eq⟩
    obtain ⟨t,cost,done⟩ := reaches lo hi
    exact ⟨lo,hi,want,t,cost,done,
      by rw [actual hi want cost done,ite_eq_left eq],cost.exact⟩
  · rintro ⟨lo,hi,want,t,cost,done,ran,_⟩
    refine ⟨lo,hi,want,?_⟩
    by_cases eq : ticks p = p.expected
    · exact eq
    · rw [actual hi want cost done,ite_eq_right eq] at ran
      cases ran

theorem counterexample (lo : 2 ≤ p.limit) (hi : p.limit ≤ 2^53)
    (want : p.expected ≤ 2^53) (wrong : ticks p ≠ p.expected) :
    ∃ t, Final p t ∧ t.x ≠ p.expected ∧
      scriptRun p (ticks p) = some (.thrown (.object 0),t) := by
  obtain ⟨t,cost,done⟩ := reaches lo hi
  exact ⟨t,done,fun h => wrong (done.1.symm.trans h),
    by rw [actual hi want cost done,ite_eq_right wrong]⟩

end JsProof.Test262.JumpCatch
