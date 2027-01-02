import FlowClassStringCompareUnit

/-! An exact counter update follows both reads. Exhausting the bound
    cannot omit any successful comparison, even without a safe-length
    assumption on the expected string. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringCaseChecks.CasesFlow
open Objects
open Values (Datum Text Number)
open Flow (Runs)
open Flow.Linear (machine effect sequence fetch expectTrue Confirms)
open StringScripts (World getter)
open StringScripts.StringFlow (Code V fire fires)
open StringUnitLoop (Measured Iterations Checked)
open StringCaseLegacy.CaseFlow (target domain Converted conversion_iff invokePlan invoke_iff)
open StringMethodLoan.LoanFlow (resolve resolve_iff borrow borrow_iff register register_iff)
variable {x y : Text} {i : Nat} {h t : World}

set_option exponentiation.threshold 4096

def walk (x y : Text) (i : Nat) : Nat → Code Unit
  | 0 => if (Number.ofNat i).lt (.ofNat y.length) then .blocked "comparison bound" else .done ()
  | k + 1 =>
    if (Number.ofNat i).lt (.ofNat y.length) then
      (two x y i).bind fun _ =>
      (expectTrue (decide ((Number.ofNat (i+1)).finiteUnits = some (false,(i+1)*2^1074)))).bind
        fun _ => walk x y (i+1) k
    else .done ()

theorem checked_in (ok : Checked x y i) : i < x.length := by
  by_cases valid : i < x.length
  · exact valid
  obtain ⟨_,bad,_⟩ := ok
  rw [Datum.read,Values.Text.atUnit_none.mpr (Nat.le_of_not_gt valid)] at bad
  cases bad

theorem walk_iff {fuel} (room : x.length ≤ i + fuel) :
    Runs machine (walk x y i fuel) h () t ↔ Iterations x y i ∧ t = h := by
  induction fuel generalizing i with
  | zero =>
    rw [walk]
    cases test : (Number.ofNat i).lt (.ofNat y.length) with
    | false =>
      constructor
      · intro ok; cases ok; exact ⟨.done test,rfl⟩
      rintro ⟨_,rfl⟩; exact .done
    | true =>
      constructor
      · intro ok; cases ok
      rintro ⟨ok,_⟩
      cases ok with
      | done exit => rw [test] at exit; cases exit
      | step _ a => exact False.elim (Nat.not_lt_of_ge room (checked_in a))
  | succ n ih =>
    rw [walk]
    cases test : (Number.ofNat i).lt (.ofNat y.length) with
    | false =>
      constructor
      · intro ok; cases ok; exact ⟨.done test,rfl⟩
      rintro ⟨_,rfl⟩; exact .done
    | true =>
      have next := ih (i:=i+1) (by rw [Nat.succ_add]; exact room)
      constructor
      · intro ok
        obtain ⟨_,_,read,rest⟩ := Runs.bind_iff.mp ok
        obtain ⟨a,rfl⟩ := two_iff.mp read
        obtain ⟨_,_,updated,last⟩ := Runs.bind_iff.mp rest
        obtain ⟨b,rfl⟩ := (Confirms.test ..).run.mp updated
        obtain ⟨it,eq⟩ := next.mp last
        exact ⟨.step test a (of_decide_eq_true b) it,eq⟩
      rintro ⟨ok,eq⟩
      cases ok with
      | done exit => rw [test] at exit; cases exit
      | step _ a b it =>
        exact .bind (two_iff.mpr ⟨a,rfl⟩) (.bind
          ((Confirms.test ..).run.mpr ⟨decide_eq_true b,rfl⟩) (next.mpr ⟨it,eq⟩))

theorem walk_all : Runs machine (walk x y 0 x.length) h () t ↔ Iterations x y 0 ∧ t = h :=
  walk_iff (by rw [Nat.zero_add]; exact Nat.le_refl _)

end JsProof.Test262.StringCaseChecks.CasesFlow
