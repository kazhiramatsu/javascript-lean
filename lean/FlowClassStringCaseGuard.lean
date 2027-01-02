import FlowClassStringCaseCall

/-! Read the right operand only after a normally completed call.
    A successful condition check skips its throw statement and keeps
    exactly the heap returned by the right operand. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringCaseLegacy.CaseFlow
open Objects
open Flow.Linear (effect sequence machine expectTrue Confirms)
open StringScripts (World)
open StringScripts.StringFlow (Code V)
open StringCalls.ArgumentFlow (input input_effect methods models)
open StringMethodLoan (Resolved)
open StringMethodLoan.LoanFlow (resolve resolve_iff borrow borrow_iff register register_iff)
open Strings.Casing (Direction)
open Strings.LocaleCase (admitted)
open Flow.UnicodeSchedule (applyCase allPoints)
open Values (Text)

def guardPlan (mode : Bool) (g : Guard) : Code Unit :=
  (invokePlan mode g.left).bind fun text =>
  (input g.right).bind fun v =>
    expectTrue (decide ((if g.negate then !(strict text v) else strict text v) = false))

def Satisfied (mode : Bool) (h : World) (g : Guard) (u : World) :=
  ∃ s t v, Called mode h g.left s t ∧ g.right.eval t = some (v,u) ∧
    (if g.negate then !(strict s v) else strict s v) = false

theorem guard_iff {mode g h u} :
    Flow.Runs machine (guardPlan mode g) h () u ↔ Satisfied mode h g u := by
  rw [guardPlan,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨s,t,left,more⟩
    obtain ⟨v,w,right,checked⟩ := Flow.Linear.joined.mp more
    obtain ⟨hit,eq⟩ := (Confirms.test ..).run.mp checked
    rw [input_effect] at right
    exact ⟨s,t,v,invoke_iff.mp left,eq.symm ▸ right,of_decide_eq_true hit⟩
  rintro ⟨s,t,v,left,right,hit⟩
  exact ⟨_,_,invoke_iff.mpr left,Flow.Linear.joined.mpr
    ⟨_,_,(input_effect ..).trans right,(Confirms.test ..).run.mpr ⟨decide_eq_true hit,rfl⟩⟩⟩

def command (mode : Bool) : Statement → Code Unit
  | .bind name x => register name x
  | .transfer dst d => borrow (target mode d) dst
  | .verify g => guardPlan mode g

theorem step_iff {stmt h u} : Flow.Runs machine (command false stmt) h () u ↔ Step h stmt u := by
  constructor
  · intro ran
    cases stmt with
    | bind =>
      obtain ⟨v,t,ok,rfl⟩ := register_iff.mp ran
      exact .bind ok
    | transfer => exact .transfer (borrow_iff.mp ran)
    | verify => exact .verify (guard_iff.mp ran)
  intro step
  cases step with
  | bind hit => exact register_iff.mpr ⟨_,_,hit,rfl⟩
  | transfer moved => exact borrow_iff.mpr moved
  | verify ok => exact guard_iff.mpr ok

theorem locale_step_iff {stmt h u} :
    Flow.Runs machine (command true stmt) h () u ↔ StringLocaleLegacy.Step h stmt u := by
  constructor
  · intro ran
    cases stmt with
    | bind =>
      obtain ⟨v,t,ok,rfl⟩ := register_iff.mp ran
      exact .bind ok
    | transfer => exact .transfer (borrow_iff.mp ran)
    | verify => exact .verify (guard_iff.mp ran)
  intro step
  cases step with
  | bind hit => exact register_iff.mpr ⟨_,_,hit,rfl⟩
  | transfer moved => exact borrow_iff.mpr moved
  | verify ok => exact guard_iff.mpr ok

end JsProof.Test262.StringCaseLegacy.CaseFlow
