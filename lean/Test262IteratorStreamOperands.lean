import Test262IteratorStreamSyntax

/-!
Read bounded for loops, unbounded incrementing generators and small
literal sequences. The loop variable must match in initialization,
test, update, and yield. Only a simple primitive may follow yield.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorStream
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (Reader take word text datum Atom)
open IteratorPlan (Method Binding staticRead hidden iterProto)
open Keyed.Constructor (nextKey doneKey valueKey)
open Assignment.Closing (Hooks returnKey)
open Iteration.Helper (Request)
open IteratorTrace (Cell Memory Response data save stuck root arrayProto helperProto)
open Iteration (Record)

namespace Read
open IteratorTrace.Read (localName yields)
open IteratorPlan.Read (count optional)

def named : Reader String := localName

def forLoop : Reader Source := fun t => do
  let t ← take [.word "for",.lp,.word "let",.word "i",.eq] t
  let (start,t) ← count t
  let (op,t) ← word (← take [.semi,.word "i"] t)
  guard (op == "<" || op == ">=")
  let up := op == "<"
  let (bound,t) ← count t
  let t ← take [.semi,.word (if up then "++" else "--"),.word "i",.rp,.lc,.word "yield"] t
  let ⟨_,_,false⟩::_ := t | none
  return (.loop up start bound,← take [.word "i",.semi,.rc,.rc] t)

def forever : Reader Source := fun t => do
  let (start,t) ← count (← take [.word "let",.word "i",.eq] t)
  let t ← take [.semi,.word "while",.lp,.word "true",.rp,.lc,.word "yield"] t
  let ⟨_,_,false⟩::_ := t | none
  return (.forever start,← take [.word "i",.semi,.word "++",.word "i",.semi,.rc,.rc] t)

def body : Reader Source := fun t => do
  if let some r := forLoop t then return r
  if let some r := forever t then return r
  let (xs,t) ← yields 18 t
  return (.yields xs,t)

def iife : Reader Source := fun t => do
  let (xs,t) ← body (← take [.lp,.word "function",.word "*",.lp,.rp,.lc] t)
  return (xs,← take [.rp,.lp,.rp] t)

def leaf : Reader Leaf := fun t => do
  if let some (v,t) := datum t then return (.literal v,t)
  let (x,t) ← named t
  return (.localVar x,t)

def commaList (elem : Reader α) (endAt : KeyedTable.Read.Atom) : Nat → Reader (List α)
  | 0 => fun _ => none
  | n+1 => fun t => do
    if let some t := take [endAt] t then return ([],t)
    let (x,t) ← elem t
    if let some t := take [endAt] t then return ([x],t)
    let (xs,t) ← commaList elem endAt n (← take [.comma] t)
    return (x::xs,t)

def list (elem : Reader α) : Reader (List α) := fun t => do
  commaList elem .rb 20 (← take [.lb] t)

def binary : Reader Binary := fun t => do
  let (op,t) ← word t
  match op with
  | "<" => return (.lt,t)
  | ">" => return (.gt,t)
  | "!==" => return (.ne,t)
  | "*" => return (.mul,t)
  | _ => none

def term : Reader Term := fun t => do
  if let some (xs,t) := list leaf t then return (.many xs,t)
  let (x,t) ← leaf t
  if let some (op,t) := binary t then
    let (y,t) ← leaf t
    return (.binary x op y,t)
  return (.single x,t)

def checkStart := take [.word "assert",.dot,.word "sameValue",.lp]

def check : Reader (String × Leaf) := fun t => do
  let (x,t) ← named (← checkStart t)
  let (y,t) ← leaf (← take [.comma] t)
  return ((x,y),← take [.rp,.semi] t)

def checks : Nat → Reader (List (String × Leaf))
  | 0 => fun _ => none
  | n+1 => fun t => do
    let some (a,t) := check t | return ([],t)
    let (as,t) ← checks n t
    return (a::as,t)

def expectedThis : Reader String := fun t => do
  let (x,t) ← named (← take [.word "this",.comma] (← checkStart t))
  return (x,← take [.rp,.semi] t)

def raises := take [.word "throw",.word "new",.word "Error",.lp,.rp,.semi]

def ending : Reader End := fun t => do
  if let some t := raises t then return (.raise,t)
  let (expr,t) ← term (← take [.word "return"] t)
  return (.give expr,← take [.semi] t)

end Read
end JsProof.Test262.IteratorStream
