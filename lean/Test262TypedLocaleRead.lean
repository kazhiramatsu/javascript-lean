import ObjectTypedLocale
import Test262TypedJoin
import Test262IteratorStreamSyntax

/-!
Read the complete hook, including the disabled toString, postfix
increment, optional second-call condition, throw, scope of the array,
reset and both assertions. Empty cases use the same helper and invocation.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedLocale
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness View)
open TypedArrayFamily (Family Factory Features)
open TypedArraySetup (factories tracks)
open TypedArrayStates (Layout bufferId targetId)
open ByteConversions (Column atIndex)
open DataViews (Bytes)
open TypedArrayIndex (Snapshot)
open KeyedTable.Read (take word text datum Reader)
open Assignments (ascii)
open TypedCallback (Parts)
open TypedCallback.Read (binding raises simple same finish nat increment)
open TypedSpecies (Input original)
open TypedWindow (Roster roster)
open TypedArrays.Locale (Ran)
open ArrayJoin (Plan Visits)
open TypedRange (Indexed Lookup)
open TypedArrayBrands (Entry resolve)
open Conversion (toStringKey valueOfKey)
open TypedJoin (ReadFrom)

abbrev Tokens := Lex.Tokens
def lexAll := IteratorStream.lexAll

inductive Site where
  | direct
  | text
  | fallback
  deriving Repr, Lean.ToExpr, DecidableEq

structure Fault where
  site : Site
  later : Bool
  expected : Nat
  deriving Repr, Lean.ToExpr

structure Program where
  input : Input
  failure : Option Fault
  deriving Repr, Lean.ToExpr

namespace Read

def locale : Parts := [.dot,.word "toLocaleString",.lp,.rp]
def sample : Parts := [.word "sample"] ++ locale
def reset : Parts := [.word "calls",.eq,.decimal 0,.semi]
def returns : Parts := [.word "return",.lc,.word "toString",.colon]
def via : Parts := [.word "undefined",.comma,.word "valueOf",.colon]

def method : Reader Family := fun t => do
  let (name,t) ← word t
  let f ← match name with
    | "Number" => some Family.numeric
    | "BigInt" => some Family.big
    | _ => none
  return (f,← take ([.dot,.word "prototype",.dot,.word "toLocaleString",.eq] ++ simple) t)

def hook : Reader Site := fun t => do
  if let some t := take returns t then
    if let some t := take via t then return (.fallback,← take simple t)
    return (.text,← take simple t)
  return (.direct,t)

def body : Reader Bool := fun t => do
  let t ← increment "calls" t
  let second := take [.word "if",.lp,.word "calls",.word ">",.decimal 1,.rp,.lc] t
  let t ← take [.word "throw",.word "new",.word "Test262Error",.lp,.rp,.semi] (second.getD t)
  let t ← if second.isSome then take [.rc] t else some t
  return (second.isSome,← take [.rc] t)

def variableArray (f : Family) : Reader (Option Column) := fun t => do
  if let some t := take (binding "arr" ++ [.lb]) t then
    let (xs,t) ← TypedCallback.Read.array f 11 t
    return (some xs,← take [.semi] t)
  return (none,t)

def build (f : Family) : Option Column → Reader Column
  | none => TypedCallback.Read.named f "sample"
  | some xs => fun t => do
    let t ← take (binding "sample" ++ [.word "new",.word "TA",.lp,.word "makeCtorArg",.lp,
      .word "arr",.rp,.rp,.semi]) t
    return (xs,t)

def abrupt (t : Tokens) : Option Program := do
  let t ← take [.word "var",.word "calls",.semi] t <|> take ([.word "var"] ++ reset) t
  let (f,t) ← method t
  let (site,t) ← hook t
  let (later,t) ← body t
  let t ← if site = .direct then take [.semi] t else take [.rc,.semi,.rc,.semi] t
  let (arr,t) ← variableArray f t
  let (family,t) ← TypedCallback.Read.family t
  guard (family = f)
  let before := take reset t
  let (xs,t) ← build f arr (before.getD t)
  let t ← if before.isSome then some t else take reset t
  let t ← take (raises "Test262Error" ++ sample ++ [.semi,.rc]) t
  let (n,t) ← nat (← take (same ++ [.word "calls",.comma]) (← finish t))
  let [] ← TypedSpecies.Read.endAll (← finish t) | none
  return ⟨⟨f,xs⟩,some ⟨site,later,n⟩⟩

def empty (t : Tokens) : Option Program := do
  let (input,t) ← TypedSpecies.Read.input t
  let t ← take (same ++ sample ++ [.comma,.str []]) t
  let [] ← TypedSpecies.Read.endAll (← finish t) | none
  return ⟨input,none⟩

end Read

def parse (t : Tokens) : Option Program := Read.abrupt t <|> Read.empty t
end JsProof.Test262.TypedLocale
