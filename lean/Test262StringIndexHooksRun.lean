import Test262StringIndexHooksOrder

/-! Each assertion has an independent closed literal, no receiver or
result escapes and no callback writes a binding. The declaration pair
is kept fixed while fresh local identities can be projected per row. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2000000
namespace JsProof.Test262.StringIndexHooks
open Objects
open Values (Datum Text)
open PrimitiveHome (key)
open DataViewPrimitive (Log ResultHeap Reply Exception noGetter read record raise)

structure Names where
  poison : String
  custom : String
  deriving Lean.ToExpr

structure Program where
  names : Names
  tests : List Test
  deriving Lean.ToExpr

def Test.check (q : Test) :=
  match q.run with
  | some tr => agrees tr.heap q.expected tr.result
  | none => false

structure Performed (q : Test) (tr : Strings.Trace Log) : Prop where
  callee : Get noGetter (realm q.fields) 16 (key "indexOf") (text q.receiver) 1
    (.normal (.object 17),realm q.fields)
  primitive : Get noGetter (realm q.fields) 15 (key "toPrimitive") (.object 15) 1
    (.normal (.symbol symbol),realm q.fields)
  invoked : Strings.Executes (ops q.fields) (realm q.fields) q.plan tr
  assertion : Agrees tr.heap q.expected tr.result

theorem performed (ok : Test.check q = true) : ∃ tr, Performed q tr := by
  unfold Test.check at ok
  split at ok
  next tr ran =>
    obtain ⟨callee,sym⟩ := selected q.fields q.receiver
    exact ⟨tr,callee,sym,Strings.run_iff.mp ran,agreed ok⟩
  next => cases ok

theorem Performed.unique (step : Performed q t) (other : Performed q u) : t = u :=
  Option.some.inj ((Strings.run_iff.mpr step.invoked).symm.trans (Strings.run_iff.mpr other.invoked))

def allPassed : List Test → Bool
  | [] => true
  | q::qs => q.check && allPassed qs

inductive Checks : List Test → List (Strings.Trace Log) → Prop where
  | done : Checks [] []
  | cons : Performed q tr → Checks qs ts → Checks (q::qs) (tr::ts)

theorem complete (ok : allPassed qs = true) : ∃ ts, Checks qs ts := by
  induction qs with
  | nil => exact ⟨[],.done⟩
  | cons q qs ih =>
    rw [allPassed,Bool.and_eq_true] at ok
    obtain ⟨tr,step⟩ := performed ok.1
    obtain ⟨ts,more⟩ := ih ok.2
    exact ⟨_,.cons step more⟩

def check (p : Program) := !p.tests.isEmpty && decide (p.names.poison ≠ p.names.custom) &&
  allPassed p.tests

def Verified (p : Program) :=
  p.tests.isEmpty = false ∧ p.names.poison ≠ p.names.custom ∧ ∃ ts, Checks p.tests ts

theorem verified (ok : check p = true) : Verified p := by
  rw [check,Bool.and_eq_true,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq] at ok
  exact ⟨ok.1.1,ok.1.2,complete ok.2⟩

end JsProof.Test262.StringIndexHooks
