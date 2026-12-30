import Test262LanguageWords
import ValueModel

/-!
Inside a string, U+2028 and U+2029 are units rather than token gaps.
The projected .length and in-bounds reads use the value semantics.
A prototype lookup cannot certify a successful indexed comparison.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.LineBreaks
open JsProof.Values (Text Datum)
open JsProof.Objects
open JsProof.Test262.Runtime (Lexeme)
open WhiteLex (Tokens Token string take)
open Directive (key number textMessage)
open LanguageWords (installed)

inductive Check where
  | length (n : Nat)
  | index (i : Nat) (expected : Text)
  | text (equal : Bool) (expected : Text)
  deriving Repr, Lean.ToExpr

def Check.valid (s : Text) : Check → Bool
  | .length n => decide (s.length = n)
  | .index i v => decide (Text.atUnit s i = some v)
  | .text eq v => decide (Text.equal s v = eq)

def Check.Observed (s : Text) : Check → Prop
  | .length n =>
    s.length = n ∧ (Datum.text s).read (.length false) = (Datum.number (.ofNat n)).out
  | .index i v =>
    i < s.length ∧ Text.atUnit s i = some v ∧
    (Datum.text s).read (.unit false i) = (Datum.text v).out
  | .text true v => s = v
  | .text false v => s ≠ v

theorem Check.seen (ok : Check.valid s c = true) : Check.Observed s c := by
  cases c with
  | length n =>
    have eq : s.length = n := of_decide_eq_true ok
    rw [← eq];exact ⟨rfl,rfl⟩
  | index i v =>
    have hit : Text.atUnit s i = some v := of_decide_eq_true ok
    refine ⟨Text.atUnit_some.mp (by rw [hit];rfl),hit,?_⟩
    rw [Datum.read,hit]
  | text eq v =>
    cases eq with
    | true => exact Text.equal_iff.mp (of_decide_eq_true ok)
    | false => exact Text.unequal_iff.mp (of_decide_eq_true ok)

theorem prototype_boundary (s : Text) (i : Nat) (outside : s.length ≤ i) :
    (Datum.text s).read (.unit false i) = .prototype (.index i) ∧
    ∀ v, Check.valid s (.index i v) = false := by
  constructor
  · rw [Datum.read,Text.atUnit_none.mpr outside]
  · intro v
    rw [Check.valid,Text.atUnit_none.mpr outside]
    rfl

def property := key "prop"

def Projected (mode : Bool) (s : Text) :=
  let v := Objects.Value.primitive (.text s)
  let env := installed property v
  LanguageWords.create mode property none = some (installed property .undef) ∧
  (installed property .undef).assign (.script mode) property v = some env ∧
  env.read (.script mode) property = some v ∧
  env.target.own property = some (TopLevel.varProperty v)

theorem projected (mode : Bool) (s : Text) : Projected mode s :=
  ⟨LanguageWords.created ..,LanguageWords.reassigned ..,LanguageWords.read ..,LanguageWords.own ..⟩

inductive Program where
  | trivia
  | separated (left right : Text)
  | numbers (a b : Nat)
  | projection (s : Text) (a b c : Check)
  deriving Repr, Lean.ToExpr

def approved : Program → Bool
  | .trivia | .separated .. => true
  | .numbers a b => decide (a = b)
  | .projection s a b c => a.valid s && b.valid s && c.valid s

def raw (s : Text) : Objects.Value := .primitive (.text s)

def endSlot : Program → Option Objects.Value
  | .trivia => none
  | .separated _ t => some (raw t)
  | _ => some .undef

def scriptResult (mode : Bool) (p : Program) :=
  StaticArrow.finishScript (StaticArrow.appendValue (StaticArrow.directive mode)
    (.normal (endSlot p)))

theorem empty (mode : Bool) :
    scriptResult mode .trivia = .normal (StaticArrow.expected mode) := by
  cases mode <;> rfl

theorem inserted (mode : Bool) (a b : Text) :
    StaticArrow.finishScript (StaticArrow.appendValue (some (raw a)) (.normal (some (raw b)))) =
      scriptResult mode (.separated a b) ∧
    scriptResult mode (.separated a b) = .normal (raw b) :=
  ⟨rfl,rfl⟩

def Observed (mode : Bool) (p : Program) :=
  approved p = true ∧
  match p with
  | .trivia => scriptResult mode p = .normal (StaticArrow.expected mode)
  | .separated _ b => scriptResult mode p = .normal (raw b)
  | .numbers a b => number a = number b ∧ scriptResult mode p = .normal .undef
  | .projection s a b c =>
    Projected mode s ∧ a.Observed s ∧ b.Observed s ∧ c.Observed s ∧
    scriptResult mode p = .normal .undef

theorem evaluated (mode : Bool) (ok : approved p = true) : Observed mode p := by
  refine ⟨ok,?_⟩
  cases p with
  | trivia => exact empty mode
  | separated a b => exact (inserted mode a b).2
  | numbers a b => exact ⟨congrArg number (of_decide_eq_true ok),rfl⟩
  | projection s a b c =>
    rw [approved,Bool.and_eq_true,Bool.and_eq_true] at ok
    exact ⟨projected _ _,Check.seen ok.1.1,Check.seen ok.1.2,Check.seen ok.2,rfl⟩

end JsProof.Test262.LineBreaks
