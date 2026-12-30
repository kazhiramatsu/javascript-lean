import Test262RegExpBufferTableRead

/-! Each loop has a freshly initialized counter and a dense unmodified
table. The nested loop resets the inner index at every outer step and
computes expected by strict equality of the concatenated strings.
Only data cells are available to the loop body. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000
namespace JsProof.Test262.RegExpBufferTable
open Objects RegExpBuffer
open Values (Text Number)
open RegExpBufferCall (Built Called Observation verify recognize holder)

abbrev Entry := Text × Text
abbrev Table := List Entry
abbrev Scope := Option Table
abbrev Cases := List Query

inductive Block where
  | single (q : Query)
  | declare (table : Table)
  | each (body : Cases)
  | pairs (criterion : Text) (body : Cases)
  deriving Repr, DecidableEq, Lean.ToExpr

def env (x : Entry) : Env := ⟨some x.1,some x.2,none⟩

def paired (criterion : Text) (x y : Entry) : Env :=
  let s := x.1 ++ y.1
  ⟨some s,some (x.2 ++ y.2),some (decide (s = criterion))⟩

def fits (x : Entry) := decide (x.1.length ≤ 4503599627370495 ∧ x.2.length ≤ 4503599627370495)

def allowed (xs : Table) := decide (xs ≠ [] ∧ xs.length ≤ 4294967295) && xs.all fits

inductive Sequence (a : Anchor) (e : Env) : Cases → Prop where
  | stop : Sequence a e []
  | next : Passed a e q → Sequence a e qs → Sequence a e (q :: qs)

theorem sequence {a : Anchor} {e : Env} {qs : Cases} (ok : qs.all (good a e) = true) :
    Sequence a e qs := by
  induction qs with
  | nil => exact .stop
  | cons _ _ ih =>
    obtain ⟨first,rest⟩ := Bool.and_eq_true_iff.mp ok
    exact .next (passed first) (ih rest)

def checkEach (a : Anchor) (qs : Cases) (x : Entry) := qs.all (good a (env x))

def checkPair (a : Anchor) (criterion : Text) (qs : Cases) (x y : Entry) :=
  qs.all (good a (paired criterion x y))

def checkInner (a : Anchor) (criterion : Text) (qs : Cases) (xs : Table) (x : Entry) :=
  xs.all (checkPair a criterion qs x)

def step (a : Anchor) : Scope → Block → Option Scope
  | state,.single q => if good a {} q then some state else none
  | none,.declare xs => if allowed xs then some (some xs) else none
  | some xs,.each body =>
    if allowed xs && xs.all (checkEach a body) then some (some xs) else none
  | some xs,.pairs criterion body =>
    if allowed xs && xs.all (checkInner a criterion body xs) then some (some xs) else none
  | _,_ => none

def Inner (a : Anchor) (criterion : Text) (qs : Cases) (xs : Table) (x : Entry) :=
  DenseLoop.Run (fun y => Sequence a (paired criterion x y) qs) xs 0 xs.length

inductive Step (a : Anchor) : Scope → Block → Scope → Prop where
  | query : Passed a {} q → Step a state (.single q) state
  | init : allowed xs = true → Step a none (.declare xs) (some xs)
  | each : allowed xs = true → DenseLoop.Run (fun x => Sequence a (env x) qs) xs 0 xs.length →
      Step a (some xs) (.each qs) (some xs)
  | pair : allowed xs = true → DenseLoop.Run (Inner a criterion qs xs) xs 0 xs.length →
      Step a (some xs) (.pairs criterion qs) (some xs)

theorem size {xs} (ok : allowed xs = true) : xs.length ≤ 4294967295 :=
  (of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1).2

theorem stepped {a state b t} (ok : step a state b = some t) : Step a state b t := by
  unfold step at ok
  split at ok
  next q =>
    split at ok
    next pass => cases ok;exact .query (passed pass)
    next => cases ok
  next xs =>
    split at ok
    next bound => cases ok;exact .init bound
    next => cases ok
  next xs qs =>
    split at ok
    next checked =>
      cases ok
      obtain ⟨bound,tests⟩ := Bool.and_eq_true_iff.mp checked
      exact .each bound (DenseLoop.all (size bound) (fun _ good => sequence good) tests)
    next => cases ok
  next xs criterion qs =>
    split at ok
    next checked =>
      cases ok
      obtain ⟨bound,tests⟩ := Bool.and_eq_true_iff.mp checked
      have limit := size bound
      exact .pair bound (DenseLoop.all limit
        (fun _ row => DenseLoop.all limit (fun _ good => sequence good) row) tests)
    next => cases ok
  next => cases ok

end JsProof.Test262.RegExpBufferTable
