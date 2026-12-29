import Test262ArrayLockedVisits
import Test262TypedCallbackSyntax

/-!
The prototype index and the expected observations are read independently.
The push path uses the same factory parser as the nonextensible element
profiles. Diagnostic labels never escape the assertion helper.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayBoundary
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text datum Reader)
open TypedCallback (Parts)
open TypedCallback.Read (binding same finish)
open Assignments (ascii)
open Assign (lengthKey indexKey)
open Iteration
open Conversion (valueOfKey toStringKey)


open ArrayLocked (Made)
open Arrays.Locked (Ready)
open Integrity (close)
open Arrays (maxLength)

abbrev Tokens := Lex.Tokens
def lexAll := ArrayLocked.lexAll

structure Push where
  factories : List ArrayLocked.Factory
  value : Datum
  present : Datum
  deriving Repr, Lean.ToExpr

structure Mutation where
  index : Nat
  value : Datum
  checks : List (Key × Datum)
  tag : Text
  deriving Repr, Lean.ToExpr

inductive Program where
  | push (p : Push)
  | mutation (p : Mutation)
  deriving Repr, Lean.ToExpr

namespace Read

def proto : Parts := [.word "Array",.dot,.word "prototype"]

def index : Reader Nat := fun t => do
  let (n,t) ← ArrayLocked.Read.unsigned (← take [.lb] t)
  guard (n < maxLength)
  return (n,← take [.rb] t)

def checks : Nat → Reader (List (Key × Datum))
  | 0,_ => none
  | n+1,t => do
    let t ← take same t
    if let some rest := take [.lc,.rc] t then return ([],rest)
    let t ← take proto t
    let (k,t) ← (do
      if let some rest := take [.dot,.word "length"] t then return (lengthKey,rest)
      let (i,t) ← index t
      return (indexKey i,t))
    let (v,t) ← datum (← take [.comma] t)
    let (tail,t) ← checks n (← finish t)
    return ((k,v)::tail,t)

def mutation (t : Tokens) : Option Mutation := do
  let (n,t) ← index (← take proto t)
  let (v,t) ← datum (← take [.eq] t)
  let (results,t) ← checks 14 (← take [.semi] t)
  guard (!results.isEmpty)
  let t ← take [.dot,.word "toString",.dot,.word "call",.lp] t
  let (s,t) ← text (← take [.rp,.comma] (← take proto t))
  let [] ← finish t | none
  return ⟨n,v,results,s⟩

def label (t : Tokens) : Option Tokens := do
  let (_,t) ← text (← take [.comma,.word "entry",.lb,.decimal 0,.rb,.plus] t)
  take [.rp,.semi] t

def push (t : Tokens) : Option Push := do
  let t ← take [.lb] (← take (binding "arrayFactories") t)
  let (fs,t) ← ArrayLocked.Read.entries ArrayLocked.Read.factory 10 t
  let t ← take (ArrayLocked.Read.each "entry") (← take [.word "arrayFactories"] t)
  let t ← take (binding "length") (← take ArrayLocked.Read.prevent t)
  let t ← take [.word "array",.dot,.word "length",.semi] t
  let (v,t) ← datum (← take [.word "array",.dot,.word "push",.lp] (← take ArrayLocked.Read.caught t))
  let t ← label (← take [.rp,.semi,.rc] t)
  let t ← label (← take [.word "array",.dot,.word "length",.comma,.word "length"] (← take same t))
  let t ← take [.word "Object",.dot,.word "prototype",.dot,.word "hasOwnProperty"] (← take same t)
  let (present,t) ← datum (← take [.dot,.word "call",.lp,.word "array",.comma,.word "length",.rp,.comma] t)
  let [] ← take ArrayLocked.Read.callEnd (← label t) | none
  return ⟨fs,v,present⟩

end Read

def parse (t : Tokens) : Option Program :=
  (Read.mutation t).map Program.mutation <|> (Read.push t).map Program.push
end JsProof.Test262.ArrayBoundary
