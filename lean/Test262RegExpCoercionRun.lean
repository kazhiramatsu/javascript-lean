import Test262RegExpCoercionInput

/-! A catch can inspect an actual thrown string or perform an
instanceof SyntaxError test. A normal return would continue into the
diagnostic concatenation. The accepted path rules that continuation
out for every implementation of those later steps. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpCoercion
open Objects
open Values (Text)
open StringScripts (World State)
open RegExpInvalid (harnessName)

inductive Expected where
  | string (s : Text)
  | syntaxError
  deriving Lean.ToExpr, Repr

structure Program where
  call : Invocation
  expected : Expected
  deriving Lean.ToExpr, Repr

def observe (t : World) : Expected → Objects.Value → Bool
  | .string s,e => decide (e = .primitive (.text s))
  | .syntaxError,.object i => RegExpMatch.resolve t syntaxPath &&
      decide (Lineage.contains t i syntaxPrototype = some true)
  | .syntaxError,_ => false

inductive Observed (t : World) : Expected → Objects.Value → Prop where
  | string : Observed t (.string s) (.primitive (.text s))
  | syntaxError : RegExpMatch.Resolved t syntaxPath → Reach t i syntaxPrototype →
      Observed t .syntaxError (.object i)

theorem observed (ok : observe t expected e = true) : Observed t expected e := by
  cases expected with
  | string =>
    have same := of_decide_eq_true ok
    subst e
    exact .string
  | syntaxError =>
    cases e with
    | object i =>
      obtain ⟨path,chain⟩ := Bool.and_eq_true_iff.mp ok
      exact .syntaxError (RegExpMatch.resolved path) ((Lineage.contains_iff
        (h:=t) (i:=i) (j:=syntaxPrototype) (b:=true) (of_decide_eq_true chain)).mp rfl)
    | _ => cases ok

def check (p : Program) :=
  harnessName.check (initial p.call) &&
  match prepare p.call with
  | some a =>
    match a.run with
    | some (.throwValue e,t) => observe t p.expected e
    | _ => false
  | _ => false

def Verified (p : Program) :=
  harnessName.Read (initial p.call) ∧ ∃ a e t, Prepared p.call a ∧ Entered a (.throwValue e,t) ∧
    (∀ next : RegExpMatchAll.Matcher → World → Option (Outcome State Objects.Value),
      Outcome.after a.run next = some (.throwValue e,t)) ∧ Observed t p.expected e

theorem verified (ok : check p = true) : Verified p := by
  obtain ⟨path,ok⟩ := Bool.and_eq_true_iff.mp ok
  refine ⟨harnessName.read path,?_⟩
  split at ok
  next a found =>
    split at ok
    next e t failed =>
      have hit := entered.mp failed
      exact ⟨a,e,t,prepared found,hit,bypass hit,observed ok⟩
    next => cases ok
  next => cases ok

end JsProof.Test262.RegExpCoercion
