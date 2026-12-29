import Test262PowerBoundaryMath

/-!
Ordered power calls, comparison, first failure and diagnostic re-evaluation. On a failing branch the arithmetic is evaluated again and Number::toString contributes the actual value to the thrown message. Denotes requires stability across every allowed decimal interpretation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.PowerBoundary
open Values (Text Number)
open GradualUnderflow (magnitude ulpPower exact_power)
open GeneratorMeta (V key num unpack repack)
open AnnexProperty (allowed permit)

inductive Expected where
  | numeral (neg : Bool) (token : RoundMV.Literal)
  | infinity (neg : Bool)
  deriving Lean.ToExpr

def expected : Expected → Option Number
  | .numeral neg token => (RoundMV.evaluate token).map (signed neg)
  | .infinity neg => some (signed neg .posInfinity)

inductive Denotes : Expected → Number → Prop
  | numeral : RoundMV.Stable token x → Denotes (.numeral neg token) (signed neg x)
  | infinity : Denotes (.infinity neg) (signed neg .posInfinity)

theorem expected_iff : expected e = some y ↔ Denotes e y := by
  constructor
  · intro ok
    cases e with
    | infinity => cases ok; exact .infinity
    | numeral neg token =>
      rw [expected] at ok
      cases q : RoundMV.evaluate token <;> rw [q] at ok <;> cases ok
      exact .numeral (RoundMV.evaluate_iff.mp q)
  · intro ok
    cases ok with
    | infinity => rfl
    | numeral good => rw [expected,RoundMV.evaluate_iff.mpr good]; rfl

structure Probe where
  expression : Form
  right : Expected
  label : Text
  deriving Lean.ToExpr

abbrev Program := List Probe

structure Fault where
  actual : Number
  expected : Number
  message : Text

structure Result where
  calls : List Exponent
  error : Option Fault

def prepend (p : Probe) (result : Result) : Result :=
  {result with calls := p.expression.calls ++ result.calls}

def thrown (p : Probe) (x y : Number) (text : Text) : Result :=
  ⟨p.expression.calls ++ p.expression.calls,some ⟨x,y,p.label ++ text⟩⟩

def execute (a : Answer) : Program → Option Result
  | [] => some ⟨[],none⟩
  | p::ps => do
    let x ← value a p.expression
    let y ← expected p.right
    if x.strictEqual y then
      pure (prepend p (← execute a ps))
    else
      let repeatValue ← value a p.expression
      let text ← NumberText.render repeatValue
      guard ((p.label ++ text).length ≤ 9007199254740991)
      pure (thrown p x y text)

inductive Trace (a : Answer) : Program → Result → Prop
  | empty : Trace a [] ⟨[],none⟩
  | passed : value a p.expression = some x → Denotes p.right y →
      x.strictEqual y = true → Trace a ps out →
      Trace a (p::ps) (prepend p out)
  | failed : value a p.expression = some x → Denotes p.right y →
      x.strictEqual y = false → value a p.expression = some x →
      NumberText.render x = some s → (p.label ++ s).length ≤ 9007199254740991 →
      Trace a (p::ps) (thrown p x y s)

theorem execute_iff : execute a ps = some out ↔ Trace a ps out := by
  constructor
  · intro ok
    induction ps generalizing out with
    | nil => cases ok; exact .empty
    | cons p ps ih =>
      obtain ⟨x,actual,ok⟩ := unpack ok
      obtain ⟨y,right,ok⟩ := unpack ok
      split at ok
      next same =>
        obtain ⟨rest,tail,done⟩ := unpack ok
        cases done
        exact .passed actual (expected_iff.mp right) same (ih tail)
      next different =>
        obtain ⟨repeated,again,ok⟩ := unpack ok
        cases actual.symm.trans again
        obtain ⟨s,shown,ok⟩ := unpack ok
        obtain ⟨_,size,done⟩ := unpack ok
        cases done
        exact .failed actual (expected_iff.mp right) (Bool.eq_false_iff.mpr different)
          again shown (allowed size)
  · intro trace
    induction trace with
    | empty => rfl
    | passed actual right same _ ih =>
      refine repack actual (repack (expected_iff.mpr right) ?_)
      rw [ite_eq_left same]
      exact repack ih rfl
    | failed actual right different again shown size =>
      refine repack actual (repack (expected_iff.mpr right) ?_)
      rw [ite_eq_right (Bool.eq_false_iff.mp different)]
      exact repack again (repack shown (repack (permit size) rfl))

theorem Trace.unique (x : Trace a ps result) (y : Trace a ps other) : result = other :=
  Option.some.inj ((execute_iff.mpr x).symm.trans (execute_iff.mpr y))

theorem Trace.congr (x : Trace a ps result) (same : ∀ e, a e = b e) : Trace b ps result := by
  induction x with
  | empty => exact .empty
  | passed actual right pass _ ih =>
    rw [agreed same] at actual
    exact .passed actual right pass ih
  | failed actual right fail _ shown size =>
    rw [agreed same] at actual
    exact .failed actual right fail actual shown size

theorem Trace.offender (x : Trace a ps result) (error : result.error = some err) :
    err.actual.strictEqual err.expected = false ∧
    ∃ p ∈ ps, ∃ s, err.message = p.label ++ s ∧
      NumericText.toNumber s = some (NumberText.canonical err.actual) := by
  induction x with
  | empty => cases error
  | passed _ _ _ _ ih =>
    obtain ⟨different,q,mem,s,msg,back⟩ := ih error
    exact ⟨different,q,.tail _ mem,s,msg,back⟩
  | failed _ _ different _ shown =>
    cases error
    exact ⟨different,_,.head _,_,rfl,NumberText.roundtrip shown⟩

end JsProof.Test262.PowerBoundary
