import Test262TemporalFieldValue
import Test262TemporalFactoryOptionArray
import ObjectStringConversion
import ObjectStringSegment

/-!
A year supplied as Symbol() is allocated even when preparation stops while reading the month code. Preserve the original property creation order and distinguish presence from actual access to the symbol.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalMonthPriority
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open TemporalTypes (Part Fault Global TypeErrorInfo Clean Bag Atom Stored)
open TemporalInvalid (Realm Site)
open TemporalFieldOrder (Access scan reads)
open FieldOrder (parseCode Code)
open TemporalISOResolution (Context site keys shape supported Trial initial witness)
open TemporalFieldOrder (Prepared prepares prepared)
open IntrinsicOwn (Reads)
open Assign (lengthKey indexKey)
variable {S : Type} {w t u v z : World S} {r : Realm} {e : TypeErrorInfo}
  {f : Family} {a i j fn n : Nat} {strict : Bool} {xs : Bag} {s : Text} {fault : Fault}

def beforeYear (f : Family) := (keys f).takeWhile (fun k => decide (k ≠ .year))

theorem year_is_last (h : supported f = true) :
    keys f = beforeYear f ++ [.year] := by
  cases f <;> first | rfl | cases h

theorem year_not_before (h : supported f = true) : .year ∉ beforeYear f := by
  cases f <;> first | decide | cases h

theorem earlier (h : supported f = true) :
    .year ∉ TemporalISOResolution.leading f := by
  cases f <;> first | decide | cases h

/-- The numeric placeholder in the bag reserves a position only.
    The stored descriptor at that position holds a fresh Symbol. -/
abbrev build (r : Realm) (n : SymbolId) := TemporalFieldValue.build r .year (.symbol n)

abbrev Held (r : Realm) (n i : Nat) (xs : Bag) (w : World S) :=
  TemporalFieldValue.Held r .year (.symbol n) i xs w

abbrev YearRead (w : World S) (i n : Nat) :=
  TemporalFieldValue.ReadAt w i .year (.symbol n)

end JsProof.Test262.TemporalMonthPriority
