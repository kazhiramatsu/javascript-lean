import FlowClassCollectorMatchStep

/-! Continuation after a match advances the log exactly once. For stateful matchers monotonicity of the input cursor follows from the matched span. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpCollect.CollectionFlow
open Objects
open Objects.Assign (indexKey lengthKey)
open Objects.RegExpExec (lastKey)
open Objects.PostTest (Action)
open Values (Datum Text Number)
open Flow (Runs)
open Flow.Linear (machine effect sequence)
open RegExpMatchOrder (Log cursor advance Recorded)
open RegExpCursor (Invoked argument)
open RegExpSteps (ops)
open StringScripts (World)
variable {h t u : World} {p : Program} {q : Loop} {l : Log} {i n j atPos : Nat}
  {a : Action Exit} {why : Exit} {b : Option Nat} {s : Text}

theorem step_exact (known : Layout q h n) (small : Safe q.bound) :
    Runs machine (stepPlan true q) h a t ↔ Step q h a t :=
  ⟨fun ok => step_iff.mp (checked_step ok),fun ok => (live_step known small ok).2⟩

theorem again (known : Layout q h n) (ok : Step q h .again t) :
    Layout q t (nextPos q n) ∧ (answerAt q n).isSome = true ∧
    cursor t = cursor h + 1 ∧ (∀ k, q.bound = some k → cursor t < k) := by
  cases ok with
  | matched call push test =>
    obtain ⟨after,same,hit⟩ := matched known call
    obtain ⟨next,count,_⟩ := canonical_append after push
    refine ⟨next,hit,by rw [count,same],?_⟩
    intro k eq
    rw [eq] at test
    have chosen := test.2.2
    cases lt : decide (cursor t < k) with
    | true => exact of_decide_eq_true lt
    | false => rw [lt] at chosen;cases chosen

theorem monotone (known : Layout q h n) (range : q.input.length ≤ ArraySearch.limit)
    (hit : (answerAt q n).isSome = true) : n ≤ nextPos q n := by
  rw [nextPos]
  split
  next on =>
    have start : q.receiver.code.start (.ofNat n) = n := by
      rw [RegExpCore.Code.start,ite_eq_left on,ArraySearch.length_nat (Nat.le_trans known.within range)]
    have choice : q.receiver.code.Selected q.input (.ofNat n) (answerAt q n) :=
      RegExpCore.seek_iff.mp rfl
    unfold RegExpCore.Code.Selected at choice
    rw [start] at choice
    dsimp only at choice
    rw [ite_eq_left known.within] at choice
    cases eq : answerAt q n with
    | none => rw [eq] at hit; cases hit
    | some matchResult =>
      rw [eq] at choice
      exact Nat.le_trans choice.bounds.1 choice.bounds.2.1.bounded.1
  next => exact Nat.le_refl _

end JsProof.Test262.RegExpCollect.CollectionFlow
