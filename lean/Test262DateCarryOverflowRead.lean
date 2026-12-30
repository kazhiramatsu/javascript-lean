import Test262DateCarryOverflowExecute
import Test262StringLiteralScan

/-! Each call supplies its own pair and each observation its own
expectation. The receiver variable is confined to the last two calls. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option maxHeartbeats 2100000
namespace JsProof.Test262.DateCarryOverflow
open Objects Dates
open Values (Number)
open GeneratorMeta (key V)
open DateStatic.Example (table)
set_option exponentiation.threshold 4096

abbrev lexAll := StringLiteralScan.lexAll
abbrev Tokens := List Lex.Kind

structure Program where
  staticUTC : Pair
  construct : Pair
  setter : Pair
  deriving Lean.ToExpr

def atom : Tokens → Option (Atom × Tokens)
  | .word "Number" :: .dot :: .word "MAX_VALUE" :: rest => some (.maximum,rest)
  | .fraction n e :: rest => do return (.literal (← Decimal.ofParts false n e),rest)
  | .decimal n :: rest => do
    guard (n ≤ 9007199254740991)
    return (.literal (.ofNat n),rest)
  | _ => none

def term : Tokens → Option (Term × Tokens)
  | .sign true :: ts => do
    let (x,rest) ← atom ts
    return (⟨true,x⟩,rest)
  | ts => do
    let (x,rest) ← atom ts
    return (⟨false,x⟩,rest)

def arguments (ts : Tokens) : Option (Term × Term × Tokens) := do
  let (y,.comma :: t) ← term ts | none
  let (m,.rp :: rest) ← term t | none
  return (y,m,rest)

def expected (y m : Term) : Tokens → Option (Pair × Tokens)
  | .comma :: .word "NaN" :: .rp :: .semi :: rest => some (⟨y,m,.nan⟩,rest)
  | .comma :: .decimal 0 :: .rp :: .semi :: rest => some (⟨y,m,.posZero⟩,rest)
  | _ => none

def first : Tokens → Option (Pair × Tokens)
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word "Date" :: .dot ::
    .word "UTC" :: .lp :: ts => do
    let (y,m,rest) ← arguments ts
    expected y m rest
  | _ => none

def second : Tokens → Option (Pair × Tokens)
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word "new" ::
    .word "Date" :: .lp :: ts => do
    let (y,m,.dot :: .word "getTime" :: .lp :: .rp :: rest) ← arguments ts | none
    expected y m rest
  | _ => none

def third : Tokens → Option Pair
  | .word "var" :: .word "d" :: .gt :: .word "new" :: .word "Date" :: .lp ::
    .decimal 0 :: .rp :: .semi :: .word "d" :: .dot :: .word "setUTCFullYear" ::
    .lp :: ts => do
    let (y,m,.semi :: .word "assert" :: .dot :: .word "sameValue" :: .lp ::
        .word "d" :: .dot :: .word "getTime" :: .lp :: .rp :: rest) ← arguments ts | none
    let (p,[]) ← expected y m rest | none
    return p
  | _ => none

def parse (ts : Lex.Tokens) : Option Program := do
  let (p,t) ← first (ts.map Lex.Token.kind)
  let (q,u) ← second t
  return ⟨p,q,← third u⟩

end JsProof.Test262.DateCarryOverflow
