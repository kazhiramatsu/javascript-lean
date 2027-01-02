import JModelAtomicRetryClaims

/-!
Exact correspondence for arbitrary transcripts. The ordered machine
rejects a missing reply, a failing comparison and an incomplete poll.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.AtomicRetryCheck
open Test262 Test262.AtomicRetry AtomicRetryClaims
open Flow.Linear (machine)
variable {xs : List Nat} {rs : List Values.Text} {cs : List Claim}

theorem checked_iff : AtomicRetryClaims.Checked cs xs rs ↔ evaluate cs xs rs = true := by
  induction cs generalizing xs rs with
  | nil =>
    rw [AtomicRetryClaims.Checked,Flow.Series.empty]
    cases xs <;> cases rs <;> constructor <;> intro h <;> cases h <;> rfl
  | cons c cs ih =>
    cases c with
    | gap a n =>
      cases xs with
      | nil =>
        rw [AtomicRetryClaims.Checked,Flow.Series.cons]
        constructor
        · rintro ⟨_,one,_⟩
          rw [step,Flow.Runs.read_iff] at one
          cases one
        · intro bad; cases bad
      | cons x xs =>
        rw [AtomicRetryClaims.Checked,Flow.Series.cons,evaluate,Bool.and_eq_true,
          decide_eq_true_eq,← ih]
        constructor
        · rintro ⟨_,one,more⟩
          obtain ⟨eq,rfl⟩ := gap.mp one
          exact ⟨eq,more⟩
        · rintro ⟨eq,more⟩
          exact ⟨_,gap.mpr ⟨eq,rfl⟩,more⟩
    | loop a n text =>
      cases rs with
      | nil =>
        rw [AtomicRetryClaims.Checked,Flow.Series.cons]
        constructor
        · rintro ⟨_,one,_⟩
          rw [step,Flow.Runs.read_iff] at one
          cases one
        · intro bad; cases bad
      | cons got rs =>
        rw [AtomicRetryClaims.loop_iff,evaluate]
        cases poll xs with
        | none =>
          constructor
          · rintro ⟨_,bad,_⟩; cases bad
          · intro bad; cases bad
        | some pair =>
          obtain ⟨result,tail⟩ := pair
          dsimp only
          rw [Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq,← ih]
          constructor
          · rintro ⟨_,eq,same,ran⟩
            cases eq
            exact ⟨⟨rfl,same⟩,ran⟩
          · rintro ⟨⟨rfl,same⟩,ran⟩
            exact ⟨tail,rfl,same,ran⟩

end JsProof.JSCert.Registered.AtomicRetryCheck
