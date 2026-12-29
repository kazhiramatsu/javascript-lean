import Test262ArraySortHooksSetup
import ObjectArraySortAbort

/-!
A directive must be literally unescaped, and a postfix increment
must have no line terminator before ++. The arithmetic literals are
small enough to be exact. Error arguments in untaken branches are
checked for their expression shape.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArraySortPair
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text Reader)
open IteratorCells (State Memory plain literal)
open IteratorCells.Id (source arrayProto root control mapFn global)
open ArrayThis.Read (eq3 returned)
open ArrayThis (checkedField checked_get methodId variableSlot)
open Assign (lengthKey indexKey)
open Assignments (ascii)
open ArraySort.Abort (Allowed)
open TypedArrays.Order (Query)
open TypedArrays.Order.Abort (issue)
open ArraySort (Keyer SortKey)
open ArraySortHooks (Reads)

abbrev Tokens := Lex.Tokens
abbrev Parts := List KeyedTable.Read.Atom

def lexAll (s : String) : Result Tokens :=
  if (bytes s).contains '\\' then reject "syntax" "escaped directive"
  else ArraySortHooks.lexAll s

inductive Program where
  | numeric (x y : Nat)
  | calls (message : Text) (bound : Nat)
  deriving Lean.ToExpr, Repr

def Program.usesDefault : Program → Bool
  | .calls .. => true
  | .numeric .. => false

namespace Read

def small : Reader Nat
  | ⟨.decimal n,_,_⟩::t => if n ≤ 65535 then some (n,t) else none
  | _ => none

def branch : Parts := [.word "if",.lp,.word "this"]
def fail : Parts := [.rp,.lc,.word "throw",.word "new",.word "Test262Error",.lp]

def numeric (t : Tokens) : Option Program := do
  let (x,t) ← small (← take [.word "var",.word "global",.eq,.word "this",.semi,.lb] t)
  let (y,t) ← small (← take [.comma] t)
  let t ← take [.rb,.dot,.word "sort",.lp,.word "function",.lp,.word "x",.comma,.word "y",
    .rp,.lc,.str (ascii "use strict"),.semi] t
  let t ← eq3 (← take branch t)
  let (_,t) ← text (← take ([.word "global"] ++ fail) t)
  let t ← take ([.rp,.semi,.rc] ++ branch) t
  let (_,t) ← text (← take ([.word "!==",.word "undefined"] ++ fail) t)
  let (_,t) ← text (← take [.plus] t)
  let t ← returned (← take [.plus,.word "this",.rp,.semi,.rc] t)
  let [] ← take [.word "x",.minus,.word "y",.semi,.rc,.rp,.semi] t | none
  return .numeric x y

def calls (t : Tokens) : Option Program := do
  let t ← take [.word "var",.word "counter",.eq,.decimal 0,.semi,
    .word "var",.word "object",.eq,.lc,.word "toString",.colon,.word "function",
    .lp,.rp,.lc,.word "counter"] t
  let ⟨.word "++",_,false⟩::t := t | none
  let (s,t) ← text (← returned (← take [.semi] t))
  let t ← take [.semi,.rc,.rc,.semi,.lb,.word "object",.comma,.word "object",.rb,.dot,
    .word "sort",.lp,.rp,.semi,.word "if",.lp,.word "counter",.word "<"] t
  let (n,t) ← small t
  let (_,t) ← text (← take fail t)
  let [] ← take [.plus,.lp,.word "counter",.rp,.rp,.semi,.rc] t | none
  return .calls s n

end Read

def parse : Tokens → Option Program
  | t@(⟨.word "var",_,_⟩::⟨.word "global",_,_⟩::_) => Read.numeric t
  | t => Read.calls t
end JsProof.Test262.ArraySortPair
