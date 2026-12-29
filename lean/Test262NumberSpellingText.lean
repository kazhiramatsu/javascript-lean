import Test262NumberSpellingExponent
import ObjectStringConversion
import Test262NumberText

/-!
Reuse StringNumericLiteral and the standard whitespace classifier. Preserve all successful existing conversions, including NaN for invalid text. The joined branch requires both String conversions and the full concatenation to be representable.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.NumberSpelling
open JsProof.Values JsProof.Objects

def evaluate : Option NumericText.Literal → Option Number
  | some (.decimal sign c e) => fromParts sign c e
  | other => NumericText.evaluate other

def Value : Option NumericText.Literal → Number → Prop
  | some (.decimal sign c e),x =>
    c < 10^20 ∧ Decimal.Rounded sign (Decimal.parts c e).1 (Decimal.parts c e).2 x
  | other,x => NumericText.Value other x

def number (s : Text) :=
  if s.length ≤ 1024 then evaluate (NumericText.parse (NumericText.trim s)) else none

def Converts (s : Text) (x : Number) :=
  s.length ≤ 1024 ∧ Value (NumericText.parse (NumericText.trim s)) x

theorem evaluate_iff (lit : Option NumericText.Literal) (x : Number) :
    evaluate lit = some x ↔ Value lit x := by
  cases lit with
  | none => exact NumericText.evaluate_iff none x
  | some a =>
    cases a with
    | decimal => exact fromParts_iff
    | infinity n => exact NumericText.evaluate_iff (some (.infinity n)) x
    | integer n => exact NumericText.evaluate_iff (some (.integer n)) x

theorem number_iff : number s = some x ↔ Converts s x := by
  unfold number Converts
  split
  · rename_i ok
    exact (evaluate_iff _ _).trans ⟨fun yes => ⟨ok,yes⟩,And.right⟩
  · rename_i no
    exact ⟨fun eq => (by cases eq),fun h => False.elim (no h.1)⟩

theorem preserves (ok : NumericText.toNumber s = some x) : number s = some x := by
  unfold NumericText.toNumber at ok
  unfold number
  split at ok
  · rename_i yes
    rw [ite_eq_left yes]
    cases eq : NumericText.parse (NumericText.trim s) with
    | none => rw [eq] at ok;exact ok
    | some lit =>
      rw [eq] at ok
      cases lit with
      | decimal => exact extends_old ok
      | infinity | integer => exact ok
  · cases ok

theorem Converts.unique (a : Converts s x) (b : Converts s y) : x = y :=
  Option.some.inj ((number_iff.mpr a).symm.trans (number_iff.mpr b))

def codec : Strings.Codec := ⟨NumberText.render,fun _ => none,number⟩

theorem to_number (ok : Converts s x) :
    codec.asNumber (.primitive (.text s)) = some (.normal x) := by
  change (number s).map Objects.Completion.normal = _
  rw [number_iff.mpr ok]
  rfl

theorem text_identity (ok : s.Representable) :
    codec.asText (.primitive (.text s)) = some (.normal s) := by
  change (if Strings.allowed s then some (Objects.Completion.normal s) else none) = _
  rw [Strings.allowed_iff.mpr ok]
  rfl

inductive Argument where
  | literal (v : Text)
  | joined (first second : Text)
  deriving Repr, Lean.ToExpr

def Argument.spell (helper : Bool) : Argument → Option Text
  | .literal a => if Strings.allowed a then some a else none
  | .joined a b =>
    if helper && Strings.allowed a && Strings.allowed b && Strings.allowed (a++b) then
      some (a++b)
    else none

inductive Spelled (helper : Bool) : Argument → Text → Prop where
  | literal : a.Representable → Spelled helper (.literal a) a
  | joined : helper = true → codec.asText (.primitive (.text a)) = some (.normal a) →
      codec.asText (.primitive (.text b)) = some (.normal b) →
      a.Representable → b.Representable → (a++b).Representable →
      Spelled helper (.joined a b) (a++b)

theorem spell_iff : a.spell helper = some s ↔ Spelled helper a s := by
  constructor
  · intro ok
    cases a with
    | literal v =>
      rw [Argument.spell] at ok
      split at ok
      · rename_i good
        cases ok
        exact .literal (Strings.allowed_iff.mp good)
      · cases ok
    | joined v w =>
      rw [Argument.spell] at ok
      split at ok
      · rename_i good
        simp only [Bool.and_eq_true,Strings.allowed_iff] at good
        obtain ⟨⟨⟨installed,left⟩,right⟩,out⟩ := good
        cases ok
        exact .joined installed (text_identity left) (text_identity right) left right out
      · cases ok
  · intro done
    cases done with
    | literal valid => exact ite_eq_left (Strings.allowed_iff.mpr valid)
    | joined installed _ _ left right out =>
      rw [Argument.spell]
      apply ite_eq_left
      simp only [Bool.and_eq_true,Strings.allowed_iff]
      exact ⟨⟨⟨installed,left⟩,right⟩,out⟩

end JsProof.Test262.NumberSpelling
