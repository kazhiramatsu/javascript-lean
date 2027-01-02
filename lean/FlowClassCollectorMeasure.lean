import FlowClassCollectorFinite

/-! For an explicit bound count successful pushes. Otherwise count advances in UTF-16 code units. The final exit consumes one more step. -/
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

def Room (q : Loop) (h : World) (n remaining : Nat) : Prop :=
  match q.bound with
  | none => q.input.length ≤ n + remaining
  | some k => k ≤ cursor h + remaining

theorem decrease {m} (known : Layout q h n)
    (step : Step q h .again u) (tail : PostTest.Ran (Step q) u why t)
    (room : Room q h n m) : ∃ k, m = k+1 ∧ Room q u (nextPos q n) k := by
  obtain ⟨layout,_,count,less⟩ := again known step
  unfold Room at room ⊢
  cases bound : q.bound with
  | none =>
    rw [bound] at room
    have grows := strict_progress bound known step tail
    change q.input.length ≤ n + m at room
    cases m with
    | zero =>
      exact False.elim (Nat.not_lt_of_le room (Nat.lt_of_lt_of_le grows layout.within))
    | succ m =>
      refine ⟨m,rfl,?_⟩
      rw [Nat.add_succ,←Nat.succ_add] at room
      exact Nat.le_trans room (Nat.add_le_add_right grows _)
  | some b =>
    rw [bound] at room
    change b ≤ cursor h + m at room
    cases m with
    | zero =>
      have lt := less b bound
      rw [count] at lt
      exact False.elim (Nat.not_lt_of_le room (Nat.lt_trans (Nat.lt_succ_self _) lt))
    | succ m =>
      refine ⟨m,rfl,?_⟩
      change b ≤ cursor u + m
      rw [count,Nat.succ_add,←Nat.add_succ]
      exact room

end JsProof.Test262.RegExpCollect.CollectionFlow
