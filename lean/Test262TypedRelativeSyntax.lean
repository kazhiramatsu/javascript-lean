import Test262TypedCallbackSyntax

/-!
Restricted TypedArray.at operands, sparse literals and index callbacks.
The scanner rejects unsupported line boundaries. In particular an arrow,
postfix increment or return cannot be silently split.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRelative
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text datum Reader)
open Assignments (ascii)
open TypedCallback (Parts)
open TypedCallback.Read (same)

abbrev Tokens := Lex.Tokens
def lexAll := TypedCallback.lexAll
abbrev Elements := List (Option Datum)

inductive Argument where
  | primitive (v : Datum)
  | emptyArray | emptyFunction | freshSymbol | effect
  deriving Repr, Lean.ToExpr

structure Hook where
  start : Nat
  yields : Datum
  deriving Repr, Lean.ToExpr

inductive Want where
  | known (v : Datum)
  | filler
  | error
  deriving Repr, Lean.ToExpr

structure Query where
  arg : Argument
  want : Want
  deriving Repr, Lean.ToExpr

structure Batch where
  hook : Option Hook
  items : Elements
  tests : List Query
  count : Option Nat
  deriving Repr, Lean.ToExpr

inductive Program where
  | calls (b : Batch)
  | invalid
  deriving Repr, Lean.ToExpr

namespace Read

def endAssertion := TypedCallback.Read.finish
def small := TypedCallback.Read.nat

def value : Reader Datum := fun t => do
  let (v,t) ← datum t
  if let .text s := v then guard (s = [] ∨ s = [49])
  return (v,t)

def throws (ts : Tokens) : Option Tokens := do
  let ⟨.word "=>",_,false⟩::t ← take [.word "assert",.dot,.word "throws",.lp,
    .word "TypeError",.comma,.lp,.rp] ts | none
  take [.lc] t

def endRaises (t : Tokens) : Option Tokens := do
  endAssertion (← take [.semi,.rc] t)

def hook : Reader Hook := fun t => do
  let (n,t) ← small (← take [.word "let",.word "valueOfCallCount",.eq] t)
  let t ← take [.semi,.word "let",.word "index",.eq,.lc,.word "valueOf",.lp,.rp,
    .lc,.word "valueOfCallCount"] t
  let ⟨.word "++",_,false⟩::t := t | none
  let (next::t) ← take [.semi,.word "return"] t | none
  guard (!next.line)
  let (v,t) ← value (next::t)
  return (⟨n,v⟩,← take [.semi,.rc,.rc,.semi] t)

def argument (bound : Bool) : Reader Argument := fun t => do
  if let some t := take [.word "index"] t then
    guard bound
    return (.effect,t)
  if let some t := take [.lb,.rb] t then return (.emptyArray,t)
  if let some t := take [.word "function",.lp,.rp,.lc,.rc] t then return (.emptyFunction,t)
  if let some t := take [.word "Symbol",.lp,.rp] t then return (.freshSymbol,t)
  let (d,t) ← value t
  return (.primitive d,t)

def atCall (bound : Bool) : Reader Argument := fun t => do
  let (arg,t) ← argument bound (← take [.word "a",.dot,.word "at",.lp] t)
  return (arg,← take [.rp] t)

def slots : Nat → Reader Elements
  | 0,_ => none
  | n+1,t => do
    if let some t := take [.rb] t then return ([],t)
    if let some t := take [.comma] t then
      let (xs,t) ← slots n t
      return (none::xs,t)
    let (x,t) ← value t
    if let some t := take [.rb] t then return ([some x],t)
    let (xs,t) ← slots n (← take [.comma] t)
    return (some x::xs,t)

def array : Reader Elements := fun t => do slots 11 (← take [.lb] t)

def rest (read : Reader Query) : Nat → Reader (List Query)
  | 0,t => some ([],t)
  | n+1,t => do
    let some (x,t) := read t | return ([],t)
    let (xs,t) ← rest read n t
    return (x::xs,t)

def series (read : Reader Query) : Reader (List Query) := fun t => do
  let (x,t) ← read t
  let (xs,t) ← rest read 14 t
  return (x::xs,t)

end Read
end JsProof.Test262.TypedRelative
