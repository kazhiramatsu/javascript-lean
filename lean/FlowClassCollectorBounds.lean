import FlowClassCollectorBudget

/-! The post-test reader admits a literal bound only up to 128. Invert its concrete token alternatives and the successful guard. -/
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

theorem guard_bound {name ts tail}
    (ok : Parser.guardTest name ts = some (some n,tail)) : n ≤ 128 := by
  apply Decidable.byContradiction
  intro big
  suffices Parser.guardTest name ts = none by rw [this] at ok;cases ok
  apply Parser.guardTest.eq_3
  · intro rest eq
    cases eq
    rw [Parser.guardTest.eq_1] at ok
    cases ok
  intro obj m rest eq
  cases eq
  rw [Parser.guardTest.eq_2] at ok
  obtain ⟨_,guarded,done⟩ := Assign.bind_some_iff.mp ok
  cases done
  unfold guard at guarded
  split at guarded
  next yes => exact big yes.2
  next => cases guarded

theorem push_bound {name row ts tail}
    (ok : Parser.push name row ts = some (some n,tail)) : n ≤ 128 := by
  apply Decidable.byContradiction
  intro big
  suffices Parser.push name row ts = none by rw [this] at ok;cases ok
  apply Parser.push.eq_2
  intro cond obj value rest eq
  cases eq
  rw [Parser.push.eq_1] at ok
  obtain ⟨_,_,read⟩ := Assign.bind_some_iff.mp ok
  exact big (guard_bound read)

theorem push_safe {name row ts tail}
    (ok : Parser.push name row ts = some (b,tail)) : Safe b := by
  cases b with
  | none => trivial
  | some _ => exact Nat.le_trans (push_bound ok) (by decide)

end JsProof.Test262.RegExpCollect.CollectionFlow
