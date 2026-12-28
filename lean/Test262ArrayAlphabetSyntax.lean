import Test262ArrayFlat
import ObjectArraySortText

/-!
Sort examples with a pure comparator, mixed primitive values and a
single conversion object. The loop bound is read independently from
the input length. The two bindings can have either sorting role.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayAlphabet
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text number Reader)
open IteratorCells (State Memory plain literal Elements)
open IteratorCells.Read (binding value array)
open IteratorCells.Id (root source control expected repeated arrayCtor arrayProto global)
open Assign (lengthKey indexKey)
open ArrayThis.Read (returned bool endLine)
open ArrayPrepare.Read (small raises endRaises)
open Iteration
open IteratorCopy.Read (endAssertion)
open IteratorBuild.Read (same)
open ArrayThis (checkedField checked_get methodId variableSlot)
open ArrayPrepare (functionProto callId rangeProto freshError exception)
open ArrayEdge (pushId push)
open IteratorMutate (setValue assigned)
open Assignments (ascii)

open ArraySort (SortKey Keyer)
open ArrayFlat (Reply Reads)

abbrev Tokens := Lex.Tokens
abbrev Parts := List KeyedTable.Read.Atom
def lexAll := IteratorCells.lexAll

structure ConversionObject where
  numeric : Number
  string : Number
  deriving Repr, Lean.ToExpr, DecidableEq

structure Program where
  object : Option ConversionObject
  record : Option Nat
  left : List V
  right : List V
  sortLeft : Bool
  descending : Bool
  count : Nat
  guardNaN : Bool
  deriving Repr, Lean.ToExpr, DecidableEq

def itemId := control
def numberFn := ArrayCopy.numberId
def stringFn := ArrayCopy.speciesId
def sorter := repeated
def leftId := source
def rightId := expected
def tagFn := ArrayEdge.pushId

namespace Read

def numberMethod (name : String) : Reader Number := fun t => do
  let t ← take [.word name,.colon,.word "function",.lp,.rp,.lc] t
  let (n,t) ← number (← returned t)
  return (n,← take [.rc] t <|> take [.semi,.rc] t)

def extra : Reader (Option ConversionObject) := fun t => do
  if let some t := take (binding "obj" ++ [.lc]) t then
    let (n,t) ← numberMethod "valueOf" t
    let (m,t) ← numberMethod "toString" (← take [.comma] t)
    return (some ⟨n,m⟩,← take [.rc,.semi] t)
  return (none,t)

def item (hasObject : Bool) : Reader V := fun t => do
  if let some t := take [.word "obj"] t then
    guard hasObject
    return (.object itemId,t)
  let (d,t) ← value t
  if let .big _ := d then none else return (.primitive d,t)

def items (hasObject record : Bool) (i : Nat) : Nat → Reader (List V)
  | 0,_ => none
  | n+1,t => do
    let stop : Parts := if record then [.rc] else [.rb]
    if let some u := take stop t then return ([],u)
    let t ← if record then take [.decimal i,.colon] t else some t
    let (v,t) ← item hasObject t
    if let some t := take stop t then return ([v],t)
    let (vs,t) ← items hasObject record (i+1) n (← take [.comma] t)
    return (v::vs,t)

def first (hasObject : Bool) : Reader (List V × Option Nat) := fun t => do
  let t ← take (binding "alphabetR") t
  if let some t := take [.lb] t then
    let (xs,t) ← items hasObject false 0 42 t
    return ((xs,none),← take [.semi] t)
  let (xs,t) ← items hasObject true 0 42 (← take [.lc] t)
  let (n,t) ← small (← take [.semi,.word "alphabetR",.dot,.word "sort",.eq,
    .word "Array",.dot,.word "prototype",.dot,.word "sort",.semi,
    .word "alphabetR",.dot,.word "length",.eq] t)
  return ((xs,some n),← take [.semi] t)

def ending : Tokens → Option Tokens
  | ⟨.semi,_,_⟩::t => some t
  | a@⟨.word _,_,true⟩::t => some (a::t)
  | _ => none

def comparison : Reader Bool := fun t => do
  let some t := take (binding "myComparefn") t | return (false,t)
  let t ← take [.word "function",.lp,.word "x",.comma,.word "y",.rp,.lc] t
  let t ← take (binding "xS" ++ [.word "String",.lp,.word "x",.rp,.semi] ++
    binding "yS" ++ [.word "String",.lp,.word "y",.rp,.semi,
    .word "if",.lp,.word "xS",.word "<",.word "yS",.rp]) t
  let t ← ending (← take [.decimal 1] (← returned t))
  let t ← take [.word "if",.lp,.word "xS",.word ">",.word "yS",.rp] t
  let t ← take [.minus,.decimal 1,.semi] (← returned t)
  return (true,← ending (← take [.decimal 0,.semi,.rc] (← returned t)))

end Read
end JsProof.Test262.ArrayAlphabet
