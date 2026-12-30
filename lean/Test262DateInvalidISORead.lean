import Test262DateInvalidISOHistory
import Test262StringLiteralScan

/-! A closed, synchronous wrapper and one or more calls. The only
free names are standard globals and the assertion harness. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option maxHeartbeats 2100000
namespace JsProof.Test262.DateInvalidISO
open Objects Dates
open Values (Number)
open GeneratorMeta (key V)
open Dates.CallNow (Reading)

abbrev lexAll := StringLiteralScan.lexAll
abbrev Tokens := List Lex.Kind

structure Program where
  expectsRange : Bool
  numbers : List Number
  deriving Lean.ToExpr

def unsigned : Lex.Kind → Option Number
  | .word "Infinity" => some .posInfinity
  | .word "NaN" => some .nan
  | .decimal n => if n ≤ 9007199254740991 then some (.ofNat n) else none
  | .fraction n e => Decimal.ofParts false n e
  | _ => none

def input : Tokens → Option (Number × Tokens)
  | .sign true :: term :: rest => do return ((← unsigned term).negate,rest)
  | term :: rest => do return (← unsigned term,rest)
  | [] => none

def statements : Nat → Tokens → Option (List Number)
  | n+1,.word "throwsRangeError" :: .lp :: rest => do
    let (value,.rp :: .semi :: tail) ← input rest | none
    if tail.isEmpty then return [value]
    return value :: (← statements n tail)
  | _,_ => none

def helper : Tokens → Option Tokens
  | .word "function" :: .word "throwsRangeError" :: .lp :: .word "t" :: .rp ::
    .lc :: .word "var" :: .word "date" :: .gt :: .word "new" :: .word "Date" ::
    .lp :: .rp :: .semi :: .word "date" :: .dot :: .word "setTime" :: .lp ::
    .word "t" :: .rp :: .semi :: tail => some tail
  | _ => none

def parse (ts : Lex.Tokens) : Option Program := do
  let .word "assert" :: .dot :: .word "throws" :: .lp :: .word name :: .comma ::
      .word "function" :: .lp :: .rp :: .lc :: .word "date" :: .dot ::
      .word "toISOString" :: .lp :: .rp :: .semi :: .rc :: .rp :: .semi ::
      .rc :: tail ← helper (ts.map Lex.Token.kind) | none
  guard (name == "RangeError" || name == "TypeError")
  return ⟨name == "RangeError",← statements 16 tail⟩

end JsProof.Test262.DateInvalidISO
