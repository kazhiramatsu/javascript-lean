import ObjectArrayFromText
import ObjectStringIterator
import ObjectDelete
import ObjectArraySpeciesTrace
import Test262IteratorBuild
import Test262IteratorMapRead

/-!
The source grammar distinguishes an absent property, an array
elision and an own undefined. A trailing comma alone never adds an
element. The object without length form may omit a semicolon only
across a line terminator before the following var declaration.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorCells
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open KeyedTable.Read (take word text datum number Reader)
open Assignment.Closing (Hooks)
open Keyed.Constructor (nextKey valueKey doneKey)
open Assign (lengthKey indexKey)
open IteratorObjects (iteratorKey)

open IteratorCopy.Read (endAssertion)
open IteratorBuild.Read (small equal expected instanceOf)
open IteratorCopy.Read (endObject)
open IteratorMap.Read (copy aliasName)

abbrev Tokens := Lex.Tokens
def lexAll := IteratorCopy.lexAll

abbrev Elements := List (Option Datum)
abbrev PropertiesList := List (Nat × Datum)
abbrev Observation := Nat × Datum

inductive Source where
  | array (xs : Elements)
  | text (s : Text)
  | buffer (n : Nat)
  | plain (pairs : PropertiesList)
  deriving Repr, Lean.ToExpr

inductive Program where
  | direct (source : Source) (length : Datum) (checks : List Observation)
  | failed (xs : Elements)
  | delete (original expected : Elements) (n : Nat) (pairs : PropertiesList) (i : Nat)
  | boxed (original : Elements) (n : Nat) (pairs : PropertiesList) (kind : Text)
  | missing (n : Nat) (plain : Elements) (replacement : Datum) (mapped : Elements)
  deriving Repr, Lean.ToExpr

def Program.helper : Program → Bool
  | .missing .. => true
  | _ => false

namespace Read
abbrev Atoms := List KeyedTable.Read.Atom

def value (t : Tokens) : Option (Datum × Tokens) := do
  if let some t := take [.word "Number",.dot,.word "MAX_VALUE"] t then
    return (.number (.ofBits 0x7fefffffffffffff),t)
  if let some t := take [.word "Number",.dot,.word "MIN_VALUE"] t then
    return (.number (.ofBits 1),t)
  datum t

def elements : Nat → Reader Elements
  | 0,_ => none
  | n+1,t => do
    if let some t := take [.rb] t then return ([],t)
    if let some t := take [.comma] t then
      let (ys,t) ← elements n t
      return (none::ys,t)
    let (x,t) ← value t
    if let some t := take [.rb] t then return ([some x],t)
    let (ys,t) ← elements n (← take [.comma] t)
    return (some x::ys,t)

def array (t : Tokens) : Option (Elements × Tokens) := do
  elements 10 (← take [.lb] t)

def binding (x : String) : Atoms := [.word "var",.word x,.eq]

def declaration (x : String) : Reader Elements := fun t => do
  let (xs,t) ← array (← take (binding x) t)
  return (xs,← take [.semi] t)

def pairs : Nat → Reader PropertiesList
  | 0,_ => none
  | n+1,t => do
    if let some t := take [.rc] t then return ([],t)
    let (k,t) ← small t
    let (v,t) ← value (← take [.colon] t)
    if let some t := take [.rc] t then return ([(k,v)],t)
    let (xs,t) ← pairs n (← take [.comma] t)
    guard (!(xs.any (fun e => e.1 == k)))
    return ((k,v)::xs,t)

def object : Reader (Nat × PropertiesList) := fun t => do
  let (n,t) ← small (← take (binding "obj" ++ [.lc,.word "length",.colon]) t)
  guard (decide (n ≤ 10))
  let (fields,t) ← pairs 10 (← take [.comma] t)
  return ((n,fields),← take [.semi] t)

def semi (ts : Tokens) : Option Tokens := do
  if let some t := take [.semi] ts then return t
  let ⟨.word "var",_,true⟩::_ := ts | none
  return ts

def indexed : Nat → Reader (List Observation)
  | 0,_ => none
  | n+1,t => do
    let some t := take (IteratorBuild.Read.same ++ [.word "result",.lb]) t | return ([],t)
    let (i,t) ← small t
    let (v,t) ← value (← take [.rb,.comma] t)
    let (ys,t) ← indexed n (← endAssertion t)
    return ((i,v)::ys,t)

def length (out src : String) : Reader Datum := fun t => do
  let t ← take (binding out ++ copy ++ [.word src,.rp,.semi]) t
  expected [.word out,.dot,.word "length"] t

def direct (ts : Tokens) : Option Program := do
  if let some (xs,t) := declaration "array" ts then
    let (len,t) ← length "result" "array" t
    let (checks,t) ← indexed 12 t
    let t ← endAssertion (← take [.word "assert",.dot,.word "notSameValue",.lp,
      .word "result",.comma,.word "array"] t)
    let [] ← instanceOf "Array" t | none
    return .direct (.array xs) len checks
  if let some (s,t) := (take (binding "arrLikeSource") ts).bind text then
    guard (decide (s.length ≤ 12))
    let (len,t) ← length "result" "arrLikeSource" (← take [.semi] t)
    let (checks,[]) ← indexed 13 t | none
    return .direct (.text s) len checks
  if let some t := take (binding "arrayBuffer" ++ [.word "new",.word "ArrayBuffer",.lp]) ts then
    let (n,t) ← small t
    let (len,[]) ← length "result" "arrayBuffer" (← take [.rp,.semi] t) | none
    return .direct (.buffer n) len []
  let (fields,t) ← pairs 10 (← take (binding "obj" ++ [.lc]) ts)
  let (len,[]) ← length "a" "obj" (← semi t) | none
  return .direct (.plain fields) len []

end Read
end JsProof.Test262.IteratorCells
