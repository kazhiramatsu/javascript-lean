import Test262ArraySizeRealm
import Test262ArrayLockedSyntax
import ObjectIteratorAppend
import ObjectIteratorIndexedData
import Test262CompoundNumbers

/-!
Read two complete, distinct length-conversion protocols. Treating
a decoded escape sequence as a Use Strict Directive could be unsound,
so this small reader declines backslashes in the program body.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArraySizeOrder
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take text datum word number Reader)
open IteratorCopy.Read (endAssertion endObject)
open Assign (lengthKey)
open Arrays
open Arrays.SetLength (Request Invoked Evaluated Applied)
open Objects.Properties (Fields)
open Assignments (ascii)
open Assign (indexKey)
open Iteration
open ArrayLocked.Read (literal fresh)

abbrev Tokens := Lex.Tokens
abbrev Parts := List KeyedTable.Read.Atom
abbrev Items := List (Option Datum)

def lexAll (s : String) : Result Tokens :=
  if (bytes s).contains '\\' then reject "syntax" "escaped directive outside fragment"
  else ArraySize.lexAll s

inductive Method where
  | exotic (answer : Number)
  | ordinary (increment skipAt : Number)
  deriving Repr, Lean.ToExpr

inductive Observation where
  | hints (expected : List Text)
  | calls (initial expected : Number)
  deriving Repr, Lean.ToExpr

structure Example where
  items : Items
  check : Observation
  deriving Repr, Lean.ToExpr

structure Program where
  code : Method
  first : Example
  second : Example
  deriving Repr, Lean.ToExpr

def Method.helper : Method → Bool
  | .exotic _ => true
  | .ordinary .. => false

namespace Read

def assign (first : Bool) (x : String) :=
  if first then fresh x else [.word x,.eq]

def items (first : Bool) : Reader Items := fun t => do
  let (xs,t) ← literal (← take (assign first "array") t)
  return (xs,← take [.semi] t)

def lock : Parts :=
  ArraySize.Read.define "Object" ++ [.word "array",.comma,.str (ascii "length"),
    .comma,.lc,.word "writable",.colon,.word "false",.rc,.rp,.semi]

def noLine (t : Tokens) : Option Tokens :=
  match t with
  | ⟨_,_,false⟩::_ => some t
  | _ => none

def hintValues : Nat → Reader (List Text)
  | 0,_ => none
  | fuel+1,t => do
    let (s,t) ← text t
    if let some t := take [.rb] t then return ([s],t)
    let (xs,t) ← hintValues fuel (← take [.comma] t)
    return (s::xs,t)

def compare : Reader Observation := fun t => do
  let (xs,t) ← hintValues 8 (← take [.word "assert",.dot,.word "compareArray",.lp,
    .word "hints",.comma,.lb] t)
  return (.hints xs,← endAssertion t)

def zeroHints (first : Bool) : Parts := assign first "hints" ++ [.lb,.rb,.semi]

def returnsTypeError (t : Tokens) : Option Tokens := do
  let (.typeError,t) ← ArraySize.Read.throws t | none
  return t

def exotic (t : Tokens) : Option Program := do
  let (xs,t) ← items true t
  let t ← take (zeroHints true ++ fresh "length" ++ [.lc,.rc,.semi,
    .word "length",.lb,.word "Symbol",.dot,.word "toPrimitive",.rb,.eq,
    .word "function",.lp,.word "hint",.rp,.lc,.word "hints",.dot,.word "push",.lp,
    .word "hint",.rp,.semi] ++ lock ++ [.word "return"]) t
  let (n,t) ← number (← noLine t)
  let t ← returnsTypeError (← take [.semi,.rc,.semi] t)
  let t ← endAssertion (← take [.str (ascii "use strict"),.semi,.word "array",.dot,
    .word "length",.eq,.word "length",.semi,.rc] t)
  let (a,t) ← compare t
  let (ys,t) ← items false t
  let t ← take (zeroHints false ++ [.word "assert",.lp,.bang,.word "Reflect",.dot,.word "set",
    .lp,.word "array",.comma,.str (ascii "length"),.comma,.word "length",.rp]) t
  let (b,[]) ← compare (← endAssertion t) | none
  return ⟨.exotic n,⟨xs,a⟩,⟨ys,b⟩⟩

def count (first : Bool) : Reader Number := fun t => do
  let (n,t) ← number (← take (assign first "valueOfCalls") t)
  return (n,← take [.semi] t)

def expected (n : Number) : Reader Observation := fun t => do
  let (v,t) ← number (← take [.word "assert",.dot,.word "sameValue",.lp,
    .word "valueOfCalls",.comma] t)
  return (.calls n v,← endAssertion t)

def request (owner : String) := ArraySize.Read.define owner ++
  [.word "array",.comma,.str (ascii "length"),.comma,.lc,.word "value",.colon,
    .word "length",.comma,.word "writable",.colon,.word "true",.rc,.rp]

def ordinary (t : Tokens) : Option Program := do
  let (xs,t) ← items true t
  let (start,t) ← count true t
  let (delta,t) ← number (← take (fresh "length" ++ [.lc,.word "valueOf",.colon,
    .word "function",.lp,.rp,.lc,.word "valueOfCalls",.word "+="]) t)
  let (test,t) ← number (← take [.semi,.word "if",.lp,.word "valueOfCalls",.word "!=="] t)
  let t ← take ([.rp,.lc] ++ lock ++ [.rc,.word "return"]) t
  let t ← endObject (← take [.word "array",.dot,.word "length",.semi,.rc] (← noLine t))
  let t ← returnsTypeError (← take [.semi] t)
  let (a,t) ← expected start (← endAssertion (← take (request "Object" ++ [.semi,.rc]) t))
  let (ys,t) ← items false t
  let (next,t) ← count false t
  let t ← take ([.word "assert",.lp,.bang] ++ request "Reflect") t
  let (b,[]) ← expected next (← endAssertion t) | none
  return ⟨.ordinary delta test,⟨xs,a⟩,⟨ys,b⟩⟩

end Read

def parse (t : Tokens) := Read.ordinary t <|> Read.exotic t
end JsProof.Test262.ArraySizeOrder
