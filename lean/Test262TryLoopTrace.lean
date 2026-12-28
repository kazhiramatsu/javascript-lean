import Test262TryLoopTransition

/-!
A finite operational witness does not depend on the search bound. Each tick either exits the loop or leaves a continuing state after its update. Extra fuel gives the same result and smaller budgets are insufficient.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TryLoop
open TryFlow (Action Outcome)
open GeneratorMeta (unpack repack)
variable {S V : Type}

def Loop.run (m : Loop S V) : Nat → Bool → V → S → Option (Outcome S V)
  | 0,_,_,_ => none
  | n+1,pre,v,s => do
    match ← m.step pre v s with
    | .done out => pure out
    | .more next t => m.run n true next t

inductive Trace (m : Loop S V) : Nat → Bool → V → S → Outcome S V → Prop where
  | done : Step m pre v s (.done out) → Trace m 1 pre v s out
  | more : Step m pre v s (.more x t) → Trace m n true x t out → Trace m (n+1) pre v s out

variable {m : Loop S V} {n fuel : Nat} {pre : Bool} {v : V} {s : S} {out : Outcome S V}

theorem Trace.exact (run : Trace m n pre v s out) (fuel : Nat) :
    m.run fuel pre v s = if n ≤ fuel then some out else none := by
  induction run generalizing fuel with
  | done hit =>
    cases fuel with
    | zero => rfl
    | succ k => rw [Loop.run,step_iff.mpr hit,ite_eq_left (show 1 ≤ k+1 from Nat.succ_pos k)];rfl
  | more hit _ ih =>
    cases fuel with
    | zero => rfl
    | succ k =>
      rw [Loop.run,step_iff.mpr hit]
      change m.run k true _ _ = _
      simp only [ih,Nat.succ_le_succ_iff]

theorem run_iff : m.run fuel pre v s = some out ↔
    ∃ n, n ≤ fuel ∧ Trace m n pre v s out := by
  constructor
  · intro h
    induction fuel generalizing pre v s with
    | zero => cases h
    | succ k ih =>
      rw [Loop.run] at h
      obtain ⟨step,ok,h⟩ := unpack h
      cases step with
      | done => cases h;exact ⟨1,Nat.succ_pos k,.done (step_iff.mp ok)⟩
      | more x t =>
        obtain ⟨_,le,run⟩ := ih h
        exact ⟨_,Nat.succ_le_succ le,.more (step_iff.mp ok) run⟩
  · rintro ⟨_,le,run⟩
    rw [run.exact,ite_eq_left le]

theorem Trace.deterministic {k : Nat} {other : Outcome S V}
    (a : Trace m n pre v s out) (b : Trace m k pre v s other) :
    n = k ∧ out = other := by
  have le {j z u w} (x : Trace m j pre v s u) (y : Trace m z pre v s w) : j ≤ z := by
    have eq := run_iff.mpr ⟨z,Nat.le_refl z,y⟩
    by_cases h : j ≤ z
    · exact h
    · rw [x.exact,ite_eq_right h] at eq;cases eq
  have left := run_iff.mpr ⟨_,le a b,a⟩
  have right := run_iff.mpr ⟨k,Nat.le_refl k,b⟩
  exact ⟨Nat.le_antisymm (le a b) (le b a),Option.some.inj (left.symm.trans right)⟩

end JsProof.Test262.TryLoop
