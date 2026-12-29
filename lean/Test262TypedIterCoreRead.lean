import ObjectTypedIteration
import Test262TypedWindow

/-!
Read %TypedArray% iterator methods with explicit prototype or next
observations. The final next must return undefined and done. Keep
compareArray separate to bind the helper requirement at the boundary.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedIterCore
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features)
open TypedArraySetup (factories)
open TypedArrayStates (Layout)
open ByteConversions (Column atIndex)
open DataViews (Bytes)
open TypedArrayIndex (Snapshot Prepared)
open KeyedTable.Read (take word datum Reader)
open TypedCallback (Parts)
open TypedCallback.Read (binding family same finish nat)
open TypedSpecies (Input)
open TypedWindow (Roster roster)
open TypedRange (Lookup)
open TypedArrayBrands (Entry resolve)
open TypedArrays.Iter (Row Matches Trace Extends)
open Iteration.Indexed (Cells)
abbrev IterKind := Iteration.Indexed.Kind

abbrev Tokens := Lex.Tokens
def lexAll := TypedCallback.lexAll

structure Program where
  input : Input
  kind : IterKind
  expected : Option (List Row)
  deriving Repr, Lean.ToExpr

namespace Read

def getProto : Parts := [.word "Object",.dot,.word "getPrototypeOf",.lp]

def reference : Parts :=
  binding "ArrayIteratorProto" ++ getProto ++ [.lb,.rb,.lb,.word "Symbol",.dot,
    .word "iterator",.rb,.lp,.rp,.rp,.semi]

def selected (target name : String) : Reader IterKind := fun t => do
  let (s,t) ← word (← take (binding name ++ [.word target,.dot]) t)
  let k ← match s with
    | "keys" => some Iteration.Indexed.Kind.key
    | "values" => some .value
    | "entries" => some .entry
    | _ => none
  return (k,← take [.lp,.rp,.semi] t)

def creation (f : Family) (alias : Option Column) (name : String) : Reader Input := fun t => do
  let t ← take (binding name ++ [.word "new",.word "TA",.lp,.word "makeCtorArg",.lp]) t
  let (xs,t) ← match alias with
    | some xs => do pure (xs,← take [.word "sample"] t)
    | none => TypedCallback.Read.array f 11 (← take [.lb] t)
  return (⟨f,xs⟩,← take [.rp,.rp,.semi] t)

def arguments (f : Family) : Reader Input := fun t => do
  if let some t := take (binding "sample" ++ [.lb]) t then
    let (xs,t) ← TypedCallback.Read.array f 11 t
    let (fam,t) ← family (← take [.semi] t)
    guard (fam = f)
    return ← creation f (some xs) "typedArray" t
  let (fam,t) ← family t
  guard (fam = f)
  creation f none "typedArray" t

def value : Parts := [.word "next",.dot,.word "value",.comma]
def nextCall (first : Bool) : Parts :=
  (if first then binding "next" else [.word "next",.eq]) ++
    [.word "itor",.dot,.word "next",.lp,.rp,.semi]

def done (b : Bool) := take (same ++ [.word "next",.dot,.word "done",.comma,
    .word (if b then "true" else "false"),.rp,.semi])

def returned (pair : Bool) : Reader Row := fun t => do
  if pair then
    let (i,t) ← nat (← take ([.word "assert",.lp,.word "compareArray",.lp] ++ value ++ [.lb]) t)
    let (x,t) ← datum (← take [.comma] t)
    return (.pair i x,← take [.rb,.rp,.rp,.semi] t)
  let (x,t) ← datum (← take (same ++ value) t)
  return (.single x,← take [.rp,.semi] t)

def drain (pair first : Bool) : Nat → Reader (List Row)
  | 0,_ => none
  | n+1,t => do
    let t ← take (nextCall first) t
    if let some t := take (same ++ value ++ [.word "undefined",.rp,.semi]) t then
      return ([],← done true t)
    let (x,t) ← returned pair t
    let (xs,t) ← drain pair false n (← done false t)
    return (x::xs,t)

def program (pair : Bool) : Reader Program := fun t => do
  if let some t := take reference t then
    guard (!pair)
    let (f,t) ← family t
    let (src,t) ← creation f none "sample" t
    let (k,t) ← selected "sample" "iter" t
    let t ← take (same ++ getProto ++ [.word "iter",.rp,.comma,.word "ArrayIteratorProto",
      .rp,.semi]) t
    return (⟨src,k,none⟩,t)
  let (src,t) ← arguments .numeric t <|> arguments .big t
  let (k,t) ← selected "typedArray" "itor" t
  guard (decide (k = .entry) = pair)
  let (xs,t) ← drain pair true 11 t
  return (⟨src,k,some xs⟩,t)

end Read

def readFor (pair : Bool) (t : Tokens) : Option Program := do
  let (p,t) ← Read.program pair t
  let [] ← TypedSpecies.Read.endAll t | none
  return p

def parse := readFor false
end JsProof.Test262.TypedIterCore
