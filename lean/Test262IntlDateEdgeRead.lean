import Test262DateConstants
import ObjectIntlDateClipResult

/-!
A single fresh formatter, optional Date.now sample, and ordered assertions. Limit arithmetic to the harness endpoints with a numeric increment or decrement. Distinguish the call order in every range assertion.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDateEdge
open Values Objects


open JsProof.Test262.Runtime (Lexeme)
open TemporalLex (take word Reader)
open Intl.Options (ascii)

abbrev Tokens := TemporalLex.Tokens
abbrev lexAll := TemporalLex.lexAll

inductive Point where
  | clock
  | edge (last : Bool) (shift : Option Bool)
  deriving Repr, Lean.ToExpr

structure Row where
  left : Point
  right : Option Point
  throws : Bool
  deriving Repr, Lean.ToExpr

structure Program where
  range : Bool
  parts : Bool
  rows : List Row
  deriving Repr, Lean.ToExpr

def method (range parts : Bool) :=
  (if range then "formatRange" else "format") ++ (if parts then "ToParts" else "")

def operand (range : Bool) (ts : Tokens) : Option (Point × Tokens) := do
  let (k,t) ← word ts
  if k = "date" then
    guard range
    return (.clock,t)
  guard (k = "start_of_time" ∨ k = "end_of_time")
  let last := decide (k = "end_of_time")
  if let some s := take [.plus,.number 1] t then return (.edge last (some true),s)
  if let some s := take [.minus,.number 1] t then return (.edge last (some false),s)
  return (.edge last none,t)

def assertion (range parts : Bool) (ts : Tokens) : Option (Row × Tokens) := do
  let (a,t) ← word (← take [.word "assert",.dot] ts)
  let bad := decide (a = "throws")
  guard (bad || decide (a = "sameValue"))
  let t ← if bad then take [.lp,.word "RangeError",.comma,.word "function",.lp,.rp,.lc] t
    else take [.lp,.word "typeof"] t
  let (x,t) ← operand range (← take [.word "dtf",.dot,.word (method range parts),.lp] t)
  let (y,t) ← if range then do
      let (y,t) ← operand range (← take [.comma] t)
      pure (some y,t)
    else pure (none,t)
  let t ← if bad then take [.rp,.semi,.rc,.rp,.semi] t
    else take [.rp,.comma,.str (ascii (Intl.DateClip.expected parts)),.rp,.semi] t
  return (⟨x,y,bad⟩,t)

def rows (range parts : Bool) : Nat → Tokens → Option (List Row)
  | _,[] => some []
  | 0,_ => none
  | n+1,t => do
    let (r,t) ← assertion range parts t
    return r::(← rows range parts n t)

def reader (range parts : Bool) (ts : Tokens) : Option Program := do
  let t ← take [.word (if range then "const" else "var"),.word "dtf",.eq,.word "new",
    .word "Intl",.dot,.word "DateTimeFormat",.lp,.rp,.semi] ts
  let t ← if range then
      take [.word "const",.word "date",.eq,.word "Date",.dot,.word "now",.lp,.rp,.semi] t
    else some t
  return ⟨range,parts,← rows range parts 24 t⟩

def parse (ts : Tokens) : Option Program :=
  reader false false ts <|> reader false true ts <|> reader true false ts <|> reader true true ts

end JsProof.Test262.IntlDateEdge
