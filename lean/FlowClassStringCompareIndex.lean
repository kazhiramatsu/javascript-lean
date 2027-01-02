import FlowClassStringCompareSuffix

/-! A fixed bracket read has two paths. Only a missing own index
    renders the property name and follows the prototype chain. -/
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

open StringIndexRead (Read read withZero)

def indexed (s : Text) (i : Nat) : Code Datum :=
  if i ≤ 9007199254740991 then
    match Text.atUnit s i with
    | some units => .done (.text units)
    | none => fetch (NumberText.render (.ofNat i)) fun name =>
      (Flow.OrdinaryAccess.get fire StringCalls.origin (.string name)
        (.primitive (.text s)) 3).bind fun
        | .normal (.primitive d) => .done d
        | _ => .blocked "expected primitive index value"
  else .blocked "index outside safe integer range"

theorem indexed_effect (s i h) : effect (indexed s i) h = read h s i := by
  rw [indexed,StringIndexRead.read]
  by_cases safe : i ≤ 9007199254740991
  · rw [ite_eq_left safe,ite_eq_left safe]
    cases Text.atUnit s i with
    | some => rfl
    | none =>
      rw [Flow.Linear.lookup]
      cases NumberText.render (.ofNat i) with
      | none => rfl
      | some name =>
        dsimp only [Option.bind_eq_bind,Option.bind_some]
        rw [sequence,Flow.Linear.effect_of_implements (Flow.OrdinaryAccess.get_iff fires ..)]
        cases Objects.get getter h StringCalls.origin (.string name) (.primitive (.text s)) 3 with
        | none => rfl
        | some pair =>
          obtain ⟨res,w⟩ := pair
          cases res with
          | normal v => cases v <;> rfl
          | _ => rfl
  rw [ite_eq_right safe,ite_eq_right safe]
  rfl

theorem indexed_iff {d} : Runs machine (indexed x i) h d t ↔ Read h x i d t := by
  rw [Flow.Linear.runs_iff,indexed_effect]
  refine ⟨StringIndexRead.verified,?_⟩
  intro ok
  cases ok with
  | own safe valid same =>
    rw [StringIndexRead.read_own safe valid]
    rw [StringUnitLoop.indexed valid,Datum.out,Datum.out] at same
    injection same with eq _ _
    rw [eq]
  | prototype safe outside _ spelling parsed get =>
    rw [StringIndexRead.read,ite_eq_left safe,Text.atUnit_none.mpr outside,
      NumberText.render_iff.mpr ⟨spelling,parsed⟩]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [Objects.get_iff.mp get]
    rfl

theorem inherited :
    Runs machine (indexed [] 0) (withZero StringCaseLegacy.initial) (.flag true)
      (withZero StringCaseLegacy.initial) :=
  indexed_iff.mpr StringIndexRead.inherited_on_empty

theorem masked (u tail) :
    Runs machine (indexed (u::tail) 0) (withZero h) (.text [u]) (withZero h) :=
  indexed_iff.mpr (StringIndexRead.verified (StringIndexRead.masked_on_nonempty u tail))

end JsProof.Test262.StringCaseChecks.CasesFlow
