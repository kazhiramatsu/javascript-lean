import FlowClassStringAtWitness

/-! A successful callable result is forced by the same marked input under deterministic conversion. The ordinary argument branch keeps every event computed by the method. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringAtPrimitive.AtFlow
open Objects
open Values (Text Datum)
open Flow (Runs)
open Flow.Linear (machine effect sequence expectTrue Confirms insist insisting)
open StringScripts (World State getter)
open StringScripts.StringFlow (Code V fire fires)
open StringFunctionText (start fn heap)
open StringCalls.LoopFlow (fixed obtainMethod obtained)
open CallableNumeric (Marked)

theorem test_of_performed {s q} (ok : Performed s q) : Test.check s q = true := by
  have valid := input_ok ok
  obtain ⟨_,result⟩ := ok
  rcases q with ⟨arg,d⟩
  cases result with
  | expr did hit =>
    dsimp only [Test.check]
    rw [eval_iff.mpr did]
    exact decide_eq_true hit
  | callable _ all =>
    have same := Option.some.inj ((Strings.run_iff.mpr (callable_at valid marked)).symm.trans
      (Strings.run_iff.mpr (all standIn marked)))
    cases same
    exact decide_eq_true rfl

theorem from_all {s tests} (every : ∀ q ∈ tests, Performed s q) :
    List.all tests (Test.check s) = true := by
  induction tests with
  | nil => rfl
  | cons q tests ih =>
    rw [List.all_cons,Bool.and_eq_true]
    exact ⟨test_of_performed (every q (.head _)),ih (fun x mem => every x (.tail _ mem))⟩

theorem check_iff {p} : check p = true ↔ Verified p ∧ Strings.allowed p.input = true := by
  constructor
  · intro ok
    refine ⟨verified ok,?_⟩
    rw [check,Bool.and_eq_true,Bool.and_eq_true] at ok
    exact ok.1.2
  rintro ⟨⟨available,kind,every⟩,valid⟩
  rw [check,Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨decide_eq_true (kind.trans available.result.symm),valid⟩,from_all every⟩

def emptyScript : Program := ⟨functionText,[65536],[]⟩

theorem empty_gap : Verified emptyScript ∧ check emptyScript = false := by
  refine ⟨⟨available,rfl,?_⟩,rfl⟩
  intro q bad
  cases bad

end JsProof.Test262.StringAtPrimitive.AtFlow
