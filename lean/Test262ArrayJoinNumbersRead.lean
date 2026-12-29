import Test262ArrayJoinNumbersValue
import Test262IteratorStreamSyntax

/-!
Read the full decimal expression in each row, including a possible
addition. Every query stores separator and expectation independently.
The loop fixes both selected columns and the postfix line restriction.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayJoinNumbers
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take text Reader)
open Assignments (ascii)
open Values.Binary64
set_option exponentiation.threshold 4096

structure Query where
  pair : Bool
  separator : Option Text
  infixText : Text
  label : Text
  deriving Repr, Lean.ToExpr

inductive Piece where
  | start
  | row (r : Row)
  | loop
  | query (q : Query)
  | done
  deriving Repr, Lean.ToExpr

structure Program where
  rows : List Row
  queries : List Query
  deriving Repr, Lean.ToExpr

namespace Read

def literal (neg : Bool) : Reader Literal
  | ⟨.word "NaN",_,_⟩::t => if neg then none else some (.nan,t)
  | ⟨.word "Infinity",_,_⟩::t => some (.infinity neg,t)
  | ⟨.decimal n,_,_⟩::t => some (.integer neg n,t)
  | ⟨.fraction c p,_,_⟩::t => some (.fraction neg c p,t)
  | _ => none

def expression (t : Lex.Tokens) : Option (Expression × Lex.Tokens) := do
  let (x,t) ← match take [.minus] t with
    | some t => literal true t
    | none => literal false t
  match take [.plus] t with
  | none => return (.literal x,t)
  | some tail =>
    let (y,rest) ← literal false tail
    return (.sum x y,rest)

def row (t : Lex.Tokens) : Option Piece := do
  let (x,t) ← expression (← take [.lb] t)
  let (s,t) ← text (← take [.comma] t)
  let [] ← take [.rb,.comma] t | none
  return .row ⟨x,← x.eval,s⟩

def expected (pair : Bool) (t : Lex.Tokens) : Option (Text × Lex.Tokens) := do
  let t ← take [.word "expected"] t
  if !pair then return ([],t)
  let t ← take [.plus] t
  if let some rest := take [.word "expected"] t then return ([],rest)
  let (s,t) ← text t
  return (s,← take [.plus,.word "expected"] t)

def query (t : Lex.Tokens) : Option Piece := do
  let t ← take [.word "assert",.dot,.word "sameValue",.lp,.lb,.word "value"] t
  let (pair,t) := match take [.comma,.word "value"] t with
    | some tail => (true,tail)
    | none => (false,t)
  let t ← take [.rb,.dot,.word "join",.lp] t
  let (sep,t) := match text t with
    | some (s,tail) => (some s,tail)
    | none => (none,t)
  let (between,t) ← expected pair (← take [.rp,.comma] t)
  let (label,t) ← text (← take [.comma] t)
  let [] ← take [.plus,.word "expected",.rp,.semi] t | none
  return .query ⟨pair,sep,between,label⟩

def loop (t : Lex.Tokens) : Option Piece := do
  let t ← take [.rb,.semi,.word "for",.lp,.word "var",.word "i",.eq,.decimal 0,.semi,
    .word "i",.word "<",.word "cases",.dot,.word "length",.semi,.word "i"] t
  let t ← KeyedScan.postfixInc t
  let t ← take [.rp,.lc,.word "var",.word "value",.eq,.word "cases",.lb,.word "i",.rb,
    .lb,.decimal 0,.rb,.semi] t
  let [] ← take [.word "var",.word "expected",.eq,.word "cases",.lb,.word "i",.rb,
    .lb,.decimal 1,.rb,.semi] t | none
  return .loop

def other (t : Lex.Tokens) : Option Piece := do
  if let some [] := take [.word "var",.word "cases",.eq,.lb] t then return .start
  if let some [] := take [.rc] t then return .done
  loop t <|> query t

def parse (s : String) : Option Piece := do
  if ((bytes s).dropWhile whitespace).head? == some '[' then
    let .ok ts := Lex.lexAll s | none
    row ts
  else
    let .ok ts := IteratorStream.lexAll s | none
    other ts

end Read

def Piece.accept : Piece → Bool
  | .row r => r.check
  | _ => true

def readPiece (s : String) : Option Piece := do
  let p ← Read.parse s
  guard p.accept
  return p

theorem read_row {s r} (ok : readPiece s = some (.row r)) : Valid r := by
  obtain ⟨p,_,rest⟩ := unpack ok
  obtain ⟨_,yes,eq⟩ := unpack rest
  cases eq
  exact valid (guarded yes)

end JsProof.Test262.ArrayJoinNumbers
