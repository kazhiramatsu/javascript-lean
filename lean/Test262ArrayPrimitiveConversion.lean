import Test262ArrayPrimitiveRealm

/-!
ECMA-262 (2025) §§7.1.1 and 7.1.19. The closed callbacks
can produce small naturals, ordinary objects or a thrown text.
Object.prototype.toString instead supplies a text primitive.
No normal callback path can yield a Symbol.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayPrimitive
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take text datum word number Reader)
open IteratorCopy.Read (endAssertion)
open Assign (lengthKey indexKey)
open Assignments (ascii)
open Arrays

def codec : Objects.Strings.Codec where
  number x := (asLength x).map NumberText.digits
  parse := NumericText.toNumber
  big _ := none

theorem decimal_key {n : Nat} (small : n ≤ maxLength) :
    (codec.number (.ofNat n)).map Key.string = some (indexKey n) := by
  change ((asLength (.ofNat n)).map NumberText.digits).map Key.string = _
  rw [asLength_natural small]
  rfl

def ops (m : Methods) : SetLength.Methods EventLog :=
  { ArraySize.methods rangeProto with
    numbers := { (ArraySize.methods rangeProto).numbers with conversion:=conversion m, codec } }

def selected (m : Methods) (hint : Conversion.Hint) (out : Answer) :=
  Conversion.Exotic.Converts (conversion m) Symbols.Constant.toPrimitive.id
    (initial m) (some hint) (.object objectId) out

theorem no_exotic (m : Methods) (hint : Conversion.Hint) (out : Answer) :
    selected m hint out ↔ Conversion.Ordinary (conversion m) (initial m) objectId hint out := by
  have get : (conversion m).get (initial m) objectId (.symbol Symbols.Constant.toPrimitive.id)
      = some (.normal .undef,initial m) := by
    cases m with
    | mk a b => cases a <;> cases b <;> rfl
  constructor
  · intro sel
    cases sel with
    | fallback found _ rest =>
      rw [get] at found
      cases found
      exact rest
    | called found present _ _ =>
      rw [get] at found
      cases found
      cases present
    | typeError found | thrown found => rw [get] at found; cases found
    | invalid found present _ =>
      rw [get] at found
      cases found
      cases present
  · intro run
    exact .fallback get rfl run

def ComputedKey (m : Methods) :=
  Objects.Strings.Coerced (ops m).numbers (initial m) (.object objectId) .string codec.asText

theorem preferred_string {m t e} (error : Conversion.Attempts (conversion m) (initial m)
    objectId Conversion.toStringKey (.throwValue e,t)) :
    ComputedKey m (.throwValue e,t) :=
  .thrown ((no_exotic m .string _).mpr (.thrown error))

theorem preferred_number {m t e} (error : Conversion.Attempts (conversion m) (initial m)
    objectId Conversion.valueOfKey (.throwValue e,t)) :
    SetLength.Converted (ops m).numbers (.object objectId) (initial m) (.throwValue e,t) :=
  .thrown ((no_exotic m .number _).mpr (.thrown error))
end JsProof.Test262.ArrayPrimitive
