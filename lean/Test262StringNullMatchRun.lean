import Test262StringNullMatchNative

/-! Only a first-match text, null, or the numeric search result reaches
assert.sameValue. A failed match has no element at index zero. Numeric
observations use SameValue and preserve the sign of expected zero. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 14000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StringNullMatch
open Objects
open Values (Text Number)
open Strings.Sticky (Pattern)

inductive Expected where
  | noMatch
  | entry (value : Text)
  | offset (n : Number)
  deriving Repr, Lean.ToExpr

structure Action where
  subject : Text
  expected : Expected
  deriving Repr, Lean.ToExpr

structure Program where
  kind : Kind
  query : Text
  pattern : Pattern
  actions : List Action
  deriving Repr, Lean.ToExpr

def observe : Kind → Found → Expected → Bool
  | .matching,.miss,.noMatch => true
  | .matching,.hit _ v,.entry w => decide (v = w)
  | .search,.miss,.offset n => (Number.ofInt (-1)).sameValue n
  | .search,.hit i _,.offset n => (Number.ofNat i).sameValue n
  | _,_,_ => false

inductive Observed : Kind → Found → Expected → Prop where
  | noMatch : Observed .matching .miss .noMatch
  | entry : Observed .matching (.hit i v) (.entry v)
  | missing : (Number.ofInt (-1)).sameValue n = true → Observed .search .miss (.offset n)
  | position : (Number.ofNat i).sameValue n = true → Observed .search (.hit i v) (.offset n)

theorem observed (ok : observe k out x = true) : Observed k out x := by
  unfold observe at ok
  split at ok
  next => exact .noMatch
  next => cases of_decide_eq_true ok; exact .entry
  next => exact .missing ok
  next => exact .position ok
  next => cases ok

def Action.check (k : Kind) (p : Pattern) (a : Action) :=
  Strings.allowed a.subject && observe k (Strings.FirstPattern.exec p a.subject) a.expected

def check (p : Program) :=
  decide (StringSplit.Parser.pattern p.query = some p.pattern) && Strings.allowed p.query &&
    !p.actions.isEmpty && p.actions.all (Action.check p.kind p.pattern)

def Verified (p : Program) :=
  StringNullHook.Installed p.kind.method.hook ∧ p.actions ≠ [] ∧
  ∀ a ∈ p.actions, ∃ out, Ran p.kind a.subject p.query p.pattern out ∧
    Observed p.kind out a.expected

theorem verified (ok : check p = true) : Verified p := by
  rw [check,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at ok
  refine ⟨StringNullHook.installed _,?_,?_⟩
  · intro bad
    rw [bad] at ok
    cases ok.1.2
  · intro a member
    have hit := StringNullHook.each ok.2 a member
    rw [Action.check,Bool.and_eq_true] at hit
    exact ⟨_,ran _ hit.1 ok.1.1.2 (of_decide_eq_true ok.1.1.1),observed hit.2⟩

end JsProof.Test262.StringNullMatch
