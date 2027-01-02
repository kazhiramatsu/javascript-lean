import FlowClassStringCodeUnitsFile
import Test262StringCodeZero

/-! A textual input uses the same ToNumber as a static method argument. The numberCall round-trip theorem forces both the projected code unit and the return heap. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringCodeZero.ZeroFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence machine fetch insist expectTrue Confirms)
open StringScripts (World State)
open StringScripts.StringFlow (Code V)
open StringCodes (initial)
open StringCodeUnits (numberCall roundtrip)
open StringCodeUnits.UnitsFlow (project project_iff)
open Values (Text Datum Number)

theorem resolve_iff {x n} : resolve x = some n ↔ Resolved x n := by
  refine ⟨resolved,?_⟩
  intro got
  cases got with
  | number => rfl
  | cast converted =>
    rename_i s
    have run := Strings.coerce_iff.mpr converted
    change ((NumericText.toNumber s).map Objects.Completion.normal).map
      (fun r => (r,initial)) = some (.normal n,initial) at run
    rw [resolve]
    cases read : NumericText.toNumber s <;> rw [read] at run <;> cases run
    rfl

def readUnit (x : Input) : Code Datum :=
  fetch (resolve x) fun n => project (numberCall n) 0

theorem unit_iff {x d t} : Runs machine (readUnit x) initial d t ↔ Read x d ∧ t = initial := by
  rw [readUnit,Flow.Linear.runs_iff,Flow.Linear.lookup,Option.bind_eq_bind,
    Assign.bind_some_iff]
  constructor
  · rintro ⟨n,actual,run⟩
    have known := Flow.Linear.runs_iff.mp (project_iff.mpr (roundtrip n))
    obtain rfl : t = initial := congrArg Prod.snd (Option.some.inj (run.symm.trans known))
    exact ⟨⟨n,resolved actual,project_iff.mp (Flow.Linear.runs_iff.mpr run)⟩,rfl⟩
  rintro ⟨⟨n,got,read⟩,rfl⟩
  exact ⟨n,resolve_iff.mpr got,Flow.Linear.runs_iff.mp (project_iff.mpr read)⟩

def reciprocalPlan (d : Datum) : Code Datum :=
  insist (Harness.strict d positive) (.done (Harness.reciprocalOfZero d))

theorem reciprocal_iff {d q h t} :
    Runs machine (reciprocalPlan d) h q t ↔ OneOver d q ∧ t = h := by
  constructor
  · intro ran
    rw [reciprocalPlan,insist] at ran
    by_cases zero : Harness.strict d positive = true
    · rw [ite_eq_left zero] at ran
      cases ran
      exact ⟨reciprocal zero,rfl⟩
    rw [ite_eq_right zero] at ran
    cases ran
  rintro ⟨division,rfl⟩
  cases division <;> exact .done

end JsProof.Test262.StringCodeZero.ZeroFlow
