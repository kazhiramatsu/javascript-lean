import Test262IntlDurationTemporalText

/-!
Relate the two independently converted duration operands to the same method result. In the mutation case, replacement with throwing getters occurs between the two successful conversions.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDurationTemporal
open Values Objects


open Intl.Duration (Record Axis)
open Intl.Duration.Render.Helper (table)
open IntlDurationPattern (direct)

def check (parts : Bool) : Command → Bool
  | .compare text rows => decide (0 < rows.length ∧ rows.length ≤ Arrays.maxLength) &&
      rows.all (matchesInput parts text)
  | .rewrite args => match (Operand.object args).compute with
    | some d => d.valid
    | none => false

def verify (parts : Bool) (p : Program) := decide (p.parts = parts) && check parts p.command

inductive Observed (parts : Bool) : Command → Prop where
  | comparison : Batch parts text rows →
      (∀ row ∈ rows, ∃ d, Equivalent parts text row d ∧ Comparison parts d (direct row.fields)) →
      Observed parts (.compare text rows)
  | mutation : Established args d → Intl.ResultTable.Readable listStore 1 ids →
      Interleaved realm initial d → SameOutput parts d d → Observed parts (.rewrite args)

structure Passed (parts : Bool) (p : Program) : Prop where
  variant : p.parts = parts
  receiver : Entered (callsParts p)
  result : Observed parts p.command

theorem verified {parts p} (ok : verify parts p = true) : Passed parts p := by
  rw [verify,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨mode,seen⟩ := ok
  refine ⟨mode,entered (callsParts p),?_⟩
  cases cmd : p.command with
  | compare text rows =>
    rw [cmd,check,Bool.and_eq_true,decide_eq_true_eq] at seen
    refine .comparison (batch seen.1 seen.2) ?_
    intro row member
    obtain ⟨d,h⟩ := equivalent ((Values.checked_all _ _).mp seen.2 row member)
    exact ⟨d,h,comparison parts h.equal⟩
  | rewrite args =>
    rw [cmd,check] at seen
    cases made : (Operand.object args).compute with
    | none => rw [made] at seen;cases seen
    | some d =>
      rw [made] at seen
      exact .mutation (built made) rewrites.1 (changes seen) (identical parts rfl)

end JsProof.Test262.IntlDurationTemporal
