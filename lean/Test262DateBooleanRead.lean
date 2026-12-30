import Test262DateBooleanLoop
import Test262StringLiteralScan

/-! Two direct prototype assignments with constant-returning functions
and a list of abstract equality checks. No lexical shadowing or explicit
arguments. Return is subject to its line terminator restriction. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option maxHeartbeats 2100000
namespace JsProof.Test262.DateBoolean
open Objects Dates
open Values (Number)
open GeneratorMeta (key V)
open Dates.CallNow (Reading)
open DateHintRealm (fn symbol)
open Conversion (toStringKey valueOfKey)

abbrev lexAll := StringLiteralScan.lexAll
abbrev Tokens := List Lex.Kind

structure Program where
  methods : Methods
  rows : List Row
  deriving Lean.ToExpr

def value : Tokens → Option (Number × Tokens)
  | .sign neg :: .decimal n :: rest => do
    guard (n ≤ 9007199254740991)
    return (if neg then (Number.ofNat n).negate else .ofNat n,rest)
  | .decimal n :: rest => do
    guard (n ≤ 9007199254740991)
    return (.ofNat n,rest)
  | _ => none

def assign (name : String) : Tokens → Option (Number × Tokens)
  | .word "Date" :: .dot :: .word "prototype" :: .dot :: .word prop :: .gt ::
    .word "function" :: .lp :: .rp :: .lc :: .word "return" :: ts => do
      guard (prop == name)
      let (result,.semi :: .rc :: .semi :: rest) ← value ts | none
      return (result,rest)
  | _ => none

def bool : String → Option Bool
  | "true" => some true
  | "false" => some false
  | _ => none

def compare : Tokens → Option (Bool × Bool × Tokens)
  | .word "new" :: .word "Date" :: .equal false false :: .word b :: rest =>
    do return (false,← bool b,rest)
  | .word b :: .equal false false :: .word "new" :: .word "Date" :: rest =>
    do return (true,← bool b,rest)
  | _ => none

def statements : Nat → Tokens → Option (List Row)
  | n+1,.word "assert" :: .dot :: .word "sameValue" :: .lp :: ts => do
    let (left,input,.comma :: .word expected :: .rp :: .semi :: rest) ← compare ts | none
    let row : Row := ⟨left,input,← bool expected⟩
    if rest.isEmpty then return [row]
    return row :: (← statements n rest)
  | _,_ => none

def parse (ts : Lex.Tokens) : Option Program := do
  let (a,t) ← assign "toString" (ts.map Lex.Token.kind)
  let (b,u) ← assign "valueOf" t
  return ⟨⟨a,b⟩,← statements 16 u⟩

end JsProof.Test262.DateBoolean
