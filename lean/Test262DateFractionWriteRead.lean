import Test262DateFractionWriteHistory
import Test262StringLiteralScan

/-! A sequence of direct calls. A statement either discards its normal
result or supplies an explicit SameValue expectation. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option maxHeartbeats 2100000
namespace JsProof.Test262.DateFractionWrite
open Objects Dates
open Values (Number)
open GeneratorMeta (key V)
open DateTable (Table)
open DateFields (Term truncate)
set_option exponentiation.threshold 4096

abbrev lexAll := StringLiteralScan.lexAll
abbrev Tokens := List Lex.Kind

structure Program where
  rows : List Row
  deriving Lean.ToExpr

def literal (neg : Bool) : Lex.Kind → Option Term
  | .decimal n => if n ≤ 9007199254740991 then some (.integer neg n) else none
  | .fraction c e => if e ≤ 0 then some (.decimal neg c e.natAbs) else none
  | _ => none

def input : Tokens → Option (Term × Tokens)
  | .sign neg :: token :: ts => do return (← literal neg token,ts)
  | token :: ts => do return (← literal false token,ts)
  | [] => none

def call : Tokens → Option (Row × Tokens)
  | .word "new" :: .word "Date" :: .lp :: .decimal start :: .rp ::
    .dot :: .word name :: .lp :: ts => do
    guard (start ≤ 9007199254740991)
    let .set utc f ← Method.read name | none
    let (arg,.rp :: rest) ← input ts | none
    return (⟨start,utc,f,arg,none⟩,rest)
  | _ => none

def statement : Tokens → Option (Row × Tokens)
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: ts => do
    let (x,.comma :: t) ← call ts | none
    let (term,.rp :: .semi :: rest) ← input t | none
    let expected ← DateFields.number term
    return ({x with expected:=some expected},rest)
  | ts => do
    let (x,.semi :: rest) ← call ts | none
    return (x,rest)

def rows : Nat → Tokens → Option (List Row)
  | 0,_ => none
  | k+1,ts => do
    let (x,rest) ← statement ts
    if rest.isEmpty then return [x]
    return x :: (← rows k rest)

def parse (ts : Lex.Tokens) : Option Program := do
  return ⟨← rows 16 (ts.map Lex.Token.kind)⟩

end JsProof.Test262.DateFractionWrite
