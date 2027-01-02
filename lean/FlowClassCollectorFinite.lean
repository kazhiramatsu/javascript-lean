import FlowClassCollectorAdvance

/-! A stationary successful match cannot occur in a terminating loop without a length bound. This includes both non-stateful matching and a zero-width match at the current position. -/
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

theorem limited (ok : Step q h .again t) : q.input.length ≤ ArraySearch.limit := by
  cases ok with
  | matched call _ _ =>
    obtain ⟨_,_,_,ev,called⟩ := call
    cases ev
    rw [RegExpCursor.Called] at called
    cases called with
    | normal run _ =>
      cases run with
      | normal convert exec =>
        obtain ⟨rfl,_⟩ := convert_text convert
        exact (of_decide_eq_true (Bool.and_eq_true_iff.mp exec.1).1).1

theorem stationary (no : q.bound = none) (finite : PostTest.Ran (Step q) h why t)
    (known : Layout q h n) (hit : (answerAt q n).isSome = true)
    (stuck : nextPos q n = n) : False := by
  induction finite with
  | stop last =>
    cases last with
    | missing call =>
      have absent := (missed known call).2.2
      rw [absent] at hit
      cases hit
    | matched _ _ test =>
      rw [no] at test
      cases test
  | next first _ ih =>
    have next := (again known first).1
    rw [stuck] at next
    exact ih next

theorem strict_progress (no : q.bound = none) (known : Layout q h n)
    (step : Step q h .again u) (tail : PostTest.Ran (Step q) u why t) :
    n < nextPos q n := by
  obtain ⟨_,hit,_⟩ := again known step
  have weak := monotone known (limited step) hit
  exact Nat.lt_of_le_of_ne weak fun eq => stationary no (.next step tail) known hit eq.symm

end JsProof.Test262.RegExpCollect.CollectionFlow
