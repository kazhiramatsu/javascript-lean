import Test262TemporalDisplayPlural
import Test262TemporalDisplayTableRows
import Test262TemporalOptionsTrace

/-!
The two templates may interpolate only already bound strings. Each table is a dense list of two-element arrays. Values in the first and second column have distinct uses in the function body.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDisplayUnits
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalConstruct (Input Literal)
open TemporalInvalid (Realm Site Live Ready)
open TemporalLex (take Reader word string arrow)
open TemporalPrecision (Bag Pristine)
open TemporalStringPrecision (Query Saved Observed Bound bound site settings)
open Objects.Temporal.Options (Field Measure)
open Objects.Temporal.StringPrecision (Setting printValue displayDuration Printed)
open TemporalDisplayPlural (Built build supported str compute query answer)
open TemporalTypes (Available)
open IntrinsicOwn (Reads)
open Assign (indexKey lengthKey)
open GeneratorMeta (key V ascii)
variable {v : Payload} {s x y : Text} {xs : List Text} {f : Family} {u : Measure}
variable {cfg : Setting}

abbrev Tokens := TemporalLex.Tokens

structure Row where
  unit : Text
  expected : Text
  deriving Lean.ToExpr

structure Table where
  rows : List Row
  description : Text
  deriving Lean.ToExpr

structure Program where
  receiver : String
  first : Input
  one : Table
  second : Input
  two : Table
  invalid : List Text
  deriving Lean.ToExpr

def diagnostics (cs : List Char) := TemporalDisplayTable.searchLabel cs 0
  ["${description} with smallestUnit \"${smallestUnit}\"`",
   "\"${smallestUnit}\" is not a valid unit for the smallestUnit option`"]

def lexAll (s : String) : Result Tokens :=
  match TemporalInvalid.scanWith diagnostics (s.utf8ByteSize + 1) false (bytes s) with
  | some ts => .ok ts
  | none => reject "syntax" "unsupported display unit token"

namespace Read

def declaration (ts : Tokens) :=
  take [.word "function",.word "test",.lp,.word "instance",.comma,.word "expectations",.comma,
    .word "description",.rp,.lc,.word "for",.lp,.word "const",.lb,.word "smallestUnit",.comma,
    .word "expectedResult",.rb,.word "of",.word "expectations",.rp,.lc,.word "assert",.dot,
    .word "sameValue",.lp,.word "instance",.dot,.word "toString",.lp,.lc,.word "smallestUnit",
    .rc,.rp,.comma,.word "expectedResult",.comma,.word (TemporalInvalid.tag 0),.rp,.semi,.rc,.rc] ts

def rows : Nat → Reader (List Row)
  | 0 => fun _ => none
  | n+1 => fun ts => do
    if let some t := take [.rb] ts then return ([],t)
    let (name,t) ← string (← take [.lb] ts)
    let (result,t) ← string (← take [.comma] t)
    let (xs,t) ← rows n (← take [.rb,.comma] t)
    return (⟨name,result⟩::xs,t)

def table : Reader Table := fun ts => do
  let (xs,t) ← rows 11 (← take [.comma,.lb] ts)
  let (desc,t) ← string (← take [.comma] t)
  return (⟨xs,desc⟩,← take [.rp,.semi] t)

end Read

end JsProof.Test262.TemporalDisplayUnits
