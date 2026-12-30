import Test262StringCreationRealm
import ObjectIdentityCompare

/-! The closed operands have string or integer literals and binding
references. Methods are ordinary zero-parameter constant functions. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 3200000

namespace JsProof.Test262.StringDefaultHint
open Objects
open StringScripts (World State getter proto)
open PrimitiveHome (key)
open Values (Datum Text Number)

abbrev Fields := List (Text × Nat)

inductive Hook where
  | valueOf
  | toString
  deriving Repr, Lean.ToExpr

def Hook.field : Hook → Key
  | .valueOf => Conversion.valueOfKey
  | .toString => Conversion.toStringKey

inductive Right where
  | text (s : Text)
  | name (x : String)
  deriving Repr, Lean.ToExpr

inductive Query where
  | loose (x : String) (s : Text)
  | add (x : String) (y : Right)
  | field (obj x : String)
  | member (x : String) (fields : Fields)
  deriving Repr, Lean.ToExpr

inductive Command where
  | construct (x : String) (s : Option Text)
  | data (x : String) (fields : Fields)
  | install (x : String) (m : Hook) (text : Text)
  | assert (q : Query) (expected : Datum)
  deriving Repr, Lean.ToExpr

inductive Item where
  | trivia
  | instruction (c : Command)
  | function (name : String)
  | opening
  | closing
  | apply (name : String)
  deriving Repr, Lean.ToExpr

abbrev Program := List Item

end JsProof.Test262.StringDefaultHint
