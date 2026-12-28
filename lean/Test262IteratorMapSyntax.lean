import ObjectArrayFromWrites
import ObjectArrayFromLaws
import ObjectCallbackFrames
import ObjectIteratorAppend
import Test262IteratorCopyRead

/-!
Static paths for mapper assertions and a complete array-like
input grammar. A Script's this and a plain call's this are separate
expressions. Reads of undeclared names are outside the fragment.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorMap
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open KeyedTable.Read (take word text datum number Reader)
open Assignment.Closing (Hooks)
open Keyed.Constructor (nextKey valueKey doneKey)
open Assign (lengthKey indexKey)
open IteratorObjects (iteratorKey)

abbrev Tokens := Lex.Tokens
def lexAll := IteratorCopy.lexAll

inductive Root where
  | literal (v : Datum)
  | variable (x : String)
  deriving Repr, Lean.ToExpr

structure Path where
  root : Root
  fields : List Key
  deriving Repr, Lean.ToExpr

structure Check where
  left : Path
  right : Path
  deriving Repr, Lean.ToExpr

inductive Receiver where
  | implicit | explicit | global
  deriving Repr, Lean.ToExpr, DecidableEq

inductive Body where
  | args
  | values
  | receiver (kind : Receiver)
  | pair
  | lengths
  | list (xs : List Number) (factor : Number) (explicit : Bool)
  deriving Repr, Lean.ToExpr

structure Program where
  body : Body
  assertions : List Check
  second : Option (List Check) := none
  deriving Repr, Lean.ToExpr

namespace Read
open IteratorCopy.Read (endAssertion)

def field : Reader Key := fun t => do
  if let some t := take [.dot] t then
    let (x,t) ← word t
    guard (x == "length" || x == "value" || x == "args" || x == "thisArg")
    return (key x,t)
  let ⟨.decimal n,_,_⟩::t ← take [.lb] t | none
  guard (n ≤ 16)
  return (indexKey n,← take [.rb] t)

def fields : Nat → Reader (List Key)
  | 0,t => some ([],t)
  | n+1,t => do
    if let some (k,t) := field t then
      let (ks,t) ← fields n t
      return (k :: ks,t)
    return ([],t)

def path : Reader Path := fun ts => do
  if let some (v,t) := datum ts then return (⟨.literal v,[]⟩,t)
  let (x,t) ← word ts
  let (ks,t) ← fields 4 t
  return (⟨.variable x,ks⟩,t)

def assertion : Reader Check := fun t => do
  let (left,t) ← path (← take [.word "assert",.dot,.word "sameValue",.lp] t)
  let (right,t) ← path (← take [.comma] t)
  return (⟨left,right⟩,← endAssertion t)

def checks : Nat → Reader (List Check)
  | 0,_ => none
  | n+1,t => do
    if let some (a,t) := assertion t then
      let (rest,t) ← checks n t
      return (a::rest,t)
    return ([],t)

def observations : Reader (List Check) := fun ts => do
  let (xs,t) ← checks 33 ts
  guard (!xs.isEmpty)
  return (xs,t)

def tail (body : Body) (t : Tokens) : Option Program := do
  let (xs,[]) ← observations t | none
  return ⟨body,xs,none⟩

def blank (x : String) : List KeyedTable.Read.Atom :=
  [.word "var",.word x,.eq,.lc,.rc,.semi]

def empty (x : String) : List KeyedTable.Read.Atom :=
  [.word "var",.word x,.eq,.lb,.rb,.semi]

def copy : List KeyedTable.Read.Atom := [.word "Array",.dot,.word "from",.lp]

def store : List KeyedTable.Read.Atom := [.word "result",.eq]

def done : List KeyedTable.Read.Atom := [.rp,.semi]

def list (ts : Tokens) : Option Program := do
  let (a,t) ← number (← take [.word "var",.word "list",.eq,.lc,
    .str [48],.colon] ts)
  let (b,t) ← number (← take [.comma,.str [49],.colon] t)
  let (c,t) ← number (← take [.comma,.str [50],.colon] t)
  let t ← take [.comma,.word "length",.colon,.decimal 3,.rc,.semi] t
  let t ← take (empty "calls") t
  let (explicit,t) := match take (blank "thisArg") t with
    | none => (false,t)
    | some t => (true,t)
  let (factor,t) ← number (← take [.word "function",.word "mapFn",.lp,.word "value",
    .rp,.lc,.word "calls",.dot,.word "push",.lp,.lc,.word "args",.colon,.word "arguments",
    .comma,.word "thisArg",.colon,.word "this",.rc,.rp,.semi,.word "return",.word "value",
    .word "*"] t)
  let t ← take [.semi,.rc,.word "var",.word "result",.eq] t
  let t ← take [.word "list",.comma,.word "mapFn"] (← take copy t)
  let t ← if explicit then take [.comma,.word "thisArg"] t else some t
  tail (.list [a,b,c] factor explicit) (← take done t)

end Read
end JsProof.Test262.IteratorMap
