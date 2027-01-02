import FlowClassCollectorMatch

/-! Discriminate a null result from an object without using the allocated result identity to compute progress. -/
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

theorem matched (known : Layout q h n)
    (ok : Invoked q.receiver .exec h (argument q.input) (.normal (.object i),t)) :
    Layout q t (nextPos q n) ∧ cursor t = cursor h ∧ (answerAt q n).isSome = true := by
  obtain ⟨r,external,done⟩ := selected known ok
  obtain ⟨ready,count,kind⟩ := commit_frame known done
  refine ⟨ready,count,kind.symm.trans ?_⟩
  cases r with
  | some => rfl
  | none => cases external

theorem missed (known : Layout q h n)
    (ok : Invoked q.receiver .exec h (argument q.input) (.normal (.primitive .null),t)) :
    Layout q t (nextPos q n) ∧ cursor t = cursor h ∧ (answerAt q n).isSome = false := by
  obtain ⟨r,external,done⟩ := selected known ok
  obtain ⟨ready,count,kind⟩ := commit_frame known done
  refine ⟨ready,count,kind.symm.trans ?_⟩
  cases r with
  | none => rfl
  | some => cases external

end JsProof.Test262.RegExpCollect.CollectionFlow
