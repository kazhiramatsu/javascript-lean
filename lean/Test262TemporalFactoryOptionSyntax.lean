import Test262TemporalStringOption
import Test262TemporalOverflow
import Test262TemporalRecordFields

/-!
A factory test either calls from with a bound object or enumerates
an array of sources. Preserve the position of a later declaration.
Keep the handwritten order of Number and BigInt failures in each test.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 25000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalFactoryOption
open Objects Objects.Temporal Objects.Temporal.CoerceOption
open TemporalInvalid (Realm Site Ready Live Fixture)
open Objects.Temporal.Options (Field ascii)
open TemporalOverflow (Item Held Made Backed factoryOK)
open TemporalTypes (Global TypeErrorInfo)
open TemporalStringOption (Expected Clear V)
open Values (Text Number)

abbrev Tokens := TemporalLex.Tokens
abbrev lexAll := TemporalInvalid.lexAll

inductive Inputs where
  | group (xs : List Item)
  | one (arg : Item)
  deriving Lean.ToExpr

def Inputs.items : Inputs → List Item
  | .group xs => xs
  | .one x => [x]

structure Trial where
  field : Field
  reply : Text
  exp : Expected
  swapped : Bool := false
  deriving Lean.ToExpr

def Trial.bag (q : Trial) : CoerceOption.Bag := ⟨q.field,none⟩

def Trial.plan (q : Trial) (f : Family) := TemporalStringOption.plan .factory f q.field

def Trial.errors (q : Trial) : List Sample :=
  if q.swapped then [.null,.yes,.no,.symbol,.big,.number,.plain] else negatives

structure Block where
  inputs : Inputs
  trial : Trial
  deriving Lean.ToExpr

structure Program where
  family : Family
  first : Block
  next : Option Block
  deriving Lean.ToExpr

def site (f : Family) : Site := ⟨f,.fromString⟩

theorem Trial.rejected (q : Trial) (s : Sample) (mem : s ∈ q.errors) : s ∈ negatives := by
  cases alt : q.swapped with
  | false =>
    rw [Trial.errors,alt] at mem
    exact mem
  | true =>
    rw [Trial.errors,alt] at mem
    revert mem
    cases s <;> decide

end JsProof.Test262.TemporalFactoryOption
