import Test262StringSplitPowerRun
import Test262StringSplitTaggedRead

/-! Recognize an undefined separator and one of the closed limits.
The two result assertions are required. A third may compare index 0
to the original receiver. No message expression can execute code. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2000000
namespace JsProof.Test262.StringSplitPower
open Objects
open Values (Text Datum Number)
open StringScripts (World State getter proto)
open PrimitiveHome (key)
open StringSplit (splitFn splitKey arrayFn)

open Objects.Compound.Power (Engine Inputs ExactAt)

open TypedArrayBrands (Tokens Reader)
open StringSplitTagged (assertion close)

def scalar : Reader Datum
  | .word "undefined"::t => some (.undef,t)
  | .word "null"::t => some (.null,t)
  | .word "true"::t => some (.flag true,t)
  | .word "false"::t => some (.flag false,t)
  | .word "NaN"::t => some (.number .nan,t)
  | .decimal n::t => some (.number (.ofNat n),t)
  | _ => none

def powerTail : Reader Adjust
  | .sign false :: .decimal 1 :: t => some (.plusOne,t)
  | t => some (.unchanged,t)

def limit : Reader Limit
  | .decimal 2::.word "**"::.decimal n::t => do
    guard (n ≤ 53)
    let (after,t) ← powerTail t
    return (.power ⟨n,after⟩,t)
  | .lc::.word "valueOf"::.lp::.rp::.lc::.word "return"::t => do
    let (d,.semi::.rc::.rc::t) ← scalar t | none
    return (.method d,t)
  | t => do
    let (d,t) ← scalar t
    return (.scalar d,t)

def arrayCheck (out : String) : Reader Bool
  | .word "assert"::.dot::.word "sameValue"::.lp::.word "Array"::.dot::.word "isArray"::
      .lp::.word id::.rp::.comma::t => do
    guard (id == out)
    let (.flag flag,t) ← scalar t | none
    return (flag,← close t)
  | _ => none

def item (input out : String) (t : Tokens) : Option (Bool × Tokens) := do
  if let some u := assertion out t then
    let .lb::.decimal 0::.rb::.comma::.word id::t := u | none
    guard (id == input)
    return (true,← close t)
  return (false,t)

def row (input out : String) : Reader Row
  | .word lhs::.gt::.word x::.dot::.word "split"::.lp::.word "undefined"::.comma::t => do
    guard (x == input && lhs == out)
    let (arg,.rp::.semi::t) ← limit t | none
    let (flag,t) ← arrayCheck out t
    let .dot::.word "length"::.comma::.decimal n::t ← assertion out t | none
    guard (n ≤ 9007199254740991)
    let (first,t) ← item input out (← close t)
    return (⟨arg,flag,n,first⟩,t)
  | _ => none

end JsProof.Test262.StringSplitPower
