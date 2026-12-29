import Test262MathRandomDraw

/-!
The assertion message depends on the decimal presentation. Quantify over every presentation so its spelling cannot affect either comparison. Record both guard comparisons in order. The second is reached only because the first returns false.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.MathRandom
open JsProof.Values
open Compound.ArithmeticNumber (sum)

structure Program where
  bound : Nat
  expected : Text
  typeMessage : Text
  message : Text
  diagnostic : Text
  deriving Repr, Lean.ToExpr

def tag (s : String) : Text := (JsProof.bytes s).map Char.toNat

def typeOf : Datum → Text
  | .undef => tag "undefined"
  | .null => tag "object"
  | .flag _ => tag "boolean"
  | .number _ => tag "number"
  | .text _ => tag "string"
  | .big _ => tag "bigint"

inductive Event where
  | draw (index : Nat) (value : Number)
  | same (actual expected message : Text)
  | different (actual expected : Number) (message : Text)
  | compareZero (value : Number) (result : Bool)
  | compareOne (value : Number) (result : Bool)

def trace (p : Program) (display : Number → Text) (n : Nat) (x : Number) : List Event :=
  [.draw n x,.same (typeOf (.number x)) p.expected (p.typeMessage ++ display x),
    .different x .nan p.message,.compareZero x false,.compareOne x false]

inductive Body (p : Program) (display : Number → Text) : Nat → Number → List Event → Prop
  | normal (random : Sample x)
      (typeCheck : Text.equal (typeOf (.number x)) p.expected = true)
      (numeric : x.sameValue .nan = false) (first : x.lt .posZero = false)
      (second : x.ge (.ofInt 1) = false) :
      Body p display n x [.draw n x,.same (typeOf (.number x)) p.expected (p.typeMessage ++ display x),
        .different x .nan p.message,.compareZero x false,.compareOne x false]

theorem body_iff :
    Body p display n x out ↔ Sample x ∧ p.expected = tag "number" ∧ out = trace p display n x := by
  constructor
  · intro h
    cases h with
    | normal r k => exact ⟨r,(Text.equal_iff.mp k).symm,rfl⟩
  · rintro ⟨r,k,rfl⟩
    exact .normal r (Text.equal_iff.mpr k.symm) r.notNaN r.guard.1 r.guard.2

theorem Body.no_throw (ok : Body p display n x out) :
    x.isFinite = true ∧ throws x = false := by
  cases ok with
  | normal r _ _ a b => rw [throws,a,b]; exact ⟨r.finite,rfl⟩

theorem Body.erase_display (ok : Body p f n x out) (g : Number → Text) :
    Body p g n x (trace p g n x) :=
  body_iff.mpr ⟨(body_iff.mp ok).1,(body_iff.mp ok).2.1,rfl⟩

end JsProof.Test262.MathRandom
