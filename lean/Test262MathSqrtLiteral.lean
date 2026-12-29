import Test262MathSqrtExact
import Test262Lex

/-!
Number literals from the complete source. Trailing integer zeros do not contribute significant digits under §7.1.4.1.3. Accept one extra place only with a proof that removing this zero and shifting the decimal exponent preserves the exact integer.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.MathSqrt
open JsProof.Values
open Binary64 (units infinity)
open Decimal (scale significandAt significand_parity)

structure Literal where
  coefficient : Nat
  exponent : Int
  deriving Repr, Lean.ToExpr

def Literal.read (v : Literal) : Option Number :=
  if v.coefficient < 10^20 then Decimal.ofParts false v.coefficient v.exponent
  else if v.exponent = 0 ∧ v.coefficient % 10 = 0 then
    Decimal.ofParts false (v.coefficient / 10) 1
  else none

def Literal.Rounded (v : Literal) (x : Number) :=
  let r := Decimal.parts v.coefficient v.exponent
  Decimal.Rounded false r.1 r.2 x

theorem Literal.rounded {v : Literal} (hit : v.read = some x) : v.Rounded x := by
  obtain ⟨c,e⟩ := v
  unfold read at hit
  dsimp only at hit
  split at hit
  next short => exact ((Decimal.ofParts_iff _ _ _ _).mp hit).2.2
  next long =>
    split at hit
    next trail =>
      obtain ⟨rfl,zero⟩ := trail
      have same : c / 10 * 10 = c := by
        have sum := Nat.div_add_mod c 10
        rw [zero,Nat.add_zero,Nat.mul_comm] at sum
        exact sum
      have got := ((Decimal.ofParts_iff _ _ _ _).mp hit).2.2
      change Decimal.Rounded false (c/10*10) 1 x at got
      rw [same] at got
      change Decimal.Rounded false (c*1) 1 x
      rw [Nat.mul_one]; exact got
    next => cases hit

structure Row where
  argument : Literal
  expected : Literal
  deriving Repr, Lean.ToExpr

def literal : Lex.Kind → Option Literal
  | .decimal n => some ⟨n,0⟩
  | .fraction c e => some ⟨c,e⟩
  | _ => none

def decode (line : String) : Option Row := do
  let [⟨.lb,_,_⟩,u,⟨.comma,_,_⟩,v,⟨.rb,_,_⟩,⟨.comma,_,_⟩] ←
    (Lex.lexAll line).toOption | none
  return ⟨← literal u.kind,← literal v.kind⟩

def Row.valid (r : Row) :=
  match r.argument.read, r.expected.read with
  | some x, some y => check x y
  | _,_ => false

def Row.Correct (r : Row) :=
  ∃ x y, r.argument.read = some x ∧ r.expected.read = some y ∧
    NonnegativeFinite x ∧ Exact x y

theorem Row.valid_iff (r : Row) : r.valid = true ↔ r.Correct := by
  constructor
  · intro yes
    unfold valid at yes
    cases arg : r.argument.read with
    | none => rw [arg] at yes; cases yes
    | some x =>
      cases expect : r.expected.read with
      | none => rw [expect,arg] at yes; cases yes
      | some y =>
        rw [expect,arg] at yes
        exact ⟨x,y,arg,expect,check_iff.mp yes⟩
  · rintro ⟨x,y,arg,expect,n,ok⟩
    rw [valid,arg,expect]; exact check_iff.mpr ⟨n,ok⟩

theorem Row.Correct.assertion {r : Row} (valid : r.Correct) :
    ∃ x y, r.argument.Rounded x ∧ r.expected.Rounded y ∧
      NonnegativeFinite x ∧ (root x).sameValue y = true := by
  obtain ⟨x,y,arg,expect,n,res⟩ := valid
  exact ⟨x,y,Literal.rounded arg,Literal.rounded expect,n,(Number.sameValue_iff _ _).mpr (exact_iff.mpr res)⟩

end JsProof.Test262.MathSqrt
