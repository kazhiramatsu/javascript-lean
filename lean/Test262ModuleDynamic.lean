import Test262ModuleDynamicEvidence
import Test262ModuleDynamicTrace

/-!
A complete dynamic-import observation binds the original caller text
to its goal and to the supplied dependencies. Either allowed relative
timing of host rejection must reach the same handler and $DONE result.
A successful Script certificate covers both directive choices.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ModuleDynamic
open Values

open Objects
open ModuleTree (allowed)

/-- Substitution timing matters only between request and handler registration. -/
def accepts (p : Program) (c : Cause) (b early : Bool) : Bool :=
  match start p c early >>= run p c 5 with
  | none => false
  | some last => observed p c b last

def checkResult (goal : Goal) (absent : Option String) (b : Bool) : List Modules.File → Bool
  | [] => false
  | root :: deps =>
    match decode goal root.source with
    | none => false
    | some p =>
      match rejection ⟨root.name,absent,deps⟩ p.argument with
      | none => false
      | some c =>
        p.frame.entersOnce && decide (p.test.observes c = b) &&
          accepts p c b false && accepts p c b true

def check (goal : Goal) (absent : Option String) := checkResult goal absent true

def probe (goal : Goal) (absent : Option String) (graph : List Modules.File) : Option Bool :=
  if check goal absent graph then some true
  else if checkResult goal absent false graph then some false
  else none

structure Success (p : Program) (c : Cause) (early : Bool) (last : State) : Prop where
  trace : ∃ first, start p c early = some first ∧ Drives p c first last
  observation : Delivered p c last

theorem Success.unique {p c early a b} (x : Success p c early a) (y : Success p c early b) :
    a = b := by
  obtain ⟨s,h,d⟩ := x.trace
  obtain ⟨t,k,e⟩ := y.trace
  cases Option.some.inj (h.symm.trans k)
  exact d.unique e

theorem Success.no_more_jobs {p c early s} (h : Success p c early s) : s.engine.queue = [] := by
  obtain ⟨_,_,d⟩ := h.trace
  exact d.stops

theorem Success.same_observations {p c early late a b}
    (x : Success p c early a) (y : Success p c late b) :
    a.assertions = b.assertions ∧ a.reports = b.reports ∧
    a.resumed = b.resumed ∧ a.engine.unhandled = b.engine.unhandled :=
  ⟨x.observation.assertion.trans y.observation.assertion.symm,
    x.observation.reports.trans y.observation.reports.symm,
    x.observation.suspensions.trans y.observation.suspensions.symm,
    x.observation.handled.trans y.observation.handled.symm⟩

theorem accepted {p c early} (h : accepts p c true early = true) :
    ∃ last, Success p c early last := by
  unfold accepts at h
  split at h
  next => contradiction
  next last ok =>
    obtain ⟨first,start,jobs⟩ := Assign.bind_some_iff.mp ok
    exact ⟨last,⟨first,start,driven jobs⟩,delivered h⟩

def Pass (goal : Goal) (absent : Option String) (files : List Modules.File) : Prop :=
  ∃ root deps p c, files = root :: deps ∧ Reads goal root.source p ∧
    p.frame.entersOnce = true ∧ Rejects ⟨root.name,absent,deps⟩ p.argument c ∧
    p.test.observes c = true ∧ ∀ early, ∃ last, Success p c early last

theorem sound {goal absent files} (h : check goal absent files = true) :
    Pass goal absent files := by
  cases files with
  | nil => contradiction
  | cons root deps =>
    unfold check at h
    rw [checkResult] at h
    split at h
    next => contradiction
    next p read =>
      split at h
      next => contradiction
      next c cause =>
        simp only [Bool.and_eq_true_iff] at h
        obtain ⟨⟨⟨entered,expected⟩,late⟩,early⟩ := h
        refine ⟨root,deps,p,c,rfl,decoded read,entered,rejected cause,
          of_decide_eq_true expected,?_⟩
        intro now
        cases now
        · exact accepted late
        · exact accepted early

theorem both {absent files} (h : check (.script false) absent files = true) :
    ∀ strict, Pass (.script strict) absent files := by
  intro strict
  apply sound
  cases strict with
  | false => exact h
  | true =>
    cases files with
    | nil => contradiction
    | cons => simpa only [check,checkResult,strict_lex] using h

end JsProof.Test262.ModuleDynamic
