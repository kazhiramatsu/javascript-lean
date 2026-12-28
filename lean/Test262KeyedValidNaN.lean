import ObjectKeyedNaN
import Test262KeyedScan
import Test262CompoundNumbers
import Test262RealmNames
import NumberOrder
import Test262NumberExponent
import Test262Reflexivity

/-!
The pinned nans.js provides nine Number inputs. Evaluate their
primitive operations and check callback arithmetic independently of
table semantics. The abstract Number type has a single NaN value.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.KeyedValid
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Keyed.RoundTrip (Trace visits before)
set_option exponentiation.threshold 4096

abbrev Tokens := KeyedTable.Tokens
def lexAll := KeyedScan.lexAll

namespace NanInputs

def inputs : Option (List Number) := do
  let z := Number.posZero
  let product ← Compound.ArithmeticNumber.product .nan z
  let zeroRatio ← Compound.ArithmeticNumber.quotient z z
  let infRatio ← Compound.ArithmeticNumber.quotient .posInfinity .posInfinity
  let half ← Decimal.ofRatio false 1 2
  let root ← NumberExponent.run (Number.ofNat 1).negate half
  let text ← NumericText.toNumber (GeneratorMeta.ascii "Not-a-Number")
  return [.nan,.nan,product,zeroRatio,infRatio,zeroRatio.negate,root,root.negate,text]

def arithmetic (i : Nat) : Bool :=
  let n := Number.ofNat i
  decide (Number.posZero.lt n = decide (0 < i)) &&
    match i with
    | 0 => true
    | i+1 => decide (Compound.ArithmeticNumber.sum n (Number.ofNat 1).negate =
        some (Number.ofNat i))

theorem inputs_nan : inputs = some (List.replicate 9 .nan) := by kernel_rfl

theorem all_indices : (List.range 9).all arithmetic = true := by kernel_rfl

inductive Container where
  | map
  | set
  deriving Repr, Lean.ToExpr, DecidableEq

def kind : Container → Keyed.Kind
  | .map => .map
  | .set => .set

def Checked (c : Container) :=
  ∃ ns, inputs = some ns ∧ ns = List.replicate ns.length Number.nan ∧
    (List.range ns.length).all arithmetic = true ∧
    ∀ reg id, Trace reg (kind c) id [] (visits (kind c) id 0 ns.length)
      (before (kind c) ns.length)

theorem checked (c : Container) : Checked c := by
  refine ⟨_,inputs_nan,rfl,all_indices,?_⟩
  intro reg id
  exact Keyed.RoundTrip.all_nan reg (kind c) (by cases c <;> rfl) id 0 9

end NanInputs
end JsProof.Test262.KeyedValid
