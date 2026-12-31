import Test262IntlDecimalRoundInputs

/-!
When testIntl supplies Number as makeInput, compare the exact decimal parsed from
the shortest Number spelling with the original decimal. A round trip through
binary64 alone would not justify the replacement.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlRoundInput
open Values Objects


open Intl.Round (Exact)
open Values.Binary64 (infinity)
set_option exponentiation.threshold 4096

def proposed (x : Intl.Round.Decimal) : Text :=
  NumberText.signed x.negative
    (NumberText.layout ⟨x.coefficient,1074-x.places⟩)

def literal (x : Intl.Round.Decimal) :=
  NumericText.Literal.decimal x.negative x.coefficient (-(x.places : Int))

def converted (direct : Bool) (key : Text) : Bool :=
  match Intl.Round.parse key, NumericText.toNumber key with
  | some x,some (.signed sign bits) =>
    let n := Number.signed sign bits
    decide (0 < bits.val ∧ bits.val < infinity) &&
    NumberText.Witness.accepts n (proposed x) &&
    decide (NumericText.parse (proposed x) = some (literal x)) &&
    decide (direct = true → proposed x = key)
  | _,_ => false

structure Input (direct : Bool) (key : Text) (x : Intl.Round.Decimal)
    (sign : Bool) (m : Fin (infinity+1)) : Prop where
  raw : Exact key x
  parsed : NumericText.toNumber key = some (.signed sign m)
  positiveMagnitude : 0 < m.val
  finite : m.val < infinity
  digits : ∃ q, NumberText.ShortestDecimal m.val q ∧
    NumberText.spelling (.signed sign m) = NumberText.signed sign (NumberText.layout q)
  sameValue : NumericText.parse (NumberText.spelling (.signed sign m)) = some (literal x)
  unchangedKey : direct = true → NumberText.spelling (.signed sign m) = key

def Stable (direct : Bool) (key : Text) :=
  ∃ x sign m, Input direct key x sign m

theorem stable {direct key} (ok : converted direct key = true) : Stable direct key := by
  cases h : Intl.Round.parse key with
  | none => rw [converted,h] at ok; contradiction
  | some x =>
    cases num : NumericText.toNumber key with
    | none => rw [converted,h,num] at ok; contradiction
    | some n =>
      cases n with
      | nan => rw [converted,h,num] at ok; contradiction
      | signed sign m =>
        rw [converted,h,num] at ok
        simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
        obtain ⟨⟨⟨⟨lower,upper⟩,accepted⟩,exactForm⟩,whenDirect⟩ := ok
        have repr := (NumberText.render_iff.mp (NumberText.Witness.rendered accepted)).1
        obtain ⟨q,shortest,equal⟩ := NumberText.Witness.finite_shortest lower upper accepted
        exact ⟨x,sign,m,Intl.Round.parsed h,num,lower,upper,⟨q,shortest,repr.trans equal⟩,
          (congrArg NumericText.parse repr).trans exactForm,
          fun yes => repr.trans (whenDirect yes)⟩

end JsProof.Test262.IntlRoundInput
