import Test262TypedSpeciesReject

/-!
Static fragments used by the getter and species cases. Restrict the
literal species holder to one allocation at the start of a scenario.
Closures are accepted only with a matching binding. Counter getters
have their own reader so a free counter is never assumed to exist.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSpecies
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArrayStates (targetId callbackId firstId secondId target)
open TypedArrayIndex (Sample Prepared Snapshot)
open ByteConversions (Column atIndex)
open ArrayCallback (Method Invocation Trail)
open KeyedTable.Read (take word text datum Reader Atom)
open Assignments (ascii)
open TypedCallback (Call Check Query)
open TypedCallback.Read (family named finish raises simple same method checks logInit
  expected binding index logTest ret close)

open TypedArrays.Species (Arguments Produced)
open TypedArrayStates (Layout)
open TypedArrayFamily (Family)
open TypedCallback (Parts compatible)
open TypedCallback.Read (nat create)
open SpeciesConstructor (ctorKey Selected)

abbrev Tokens := Lex.Tokens
def lexAll := TypedCallback.lexAll

namespace Read

def ctor : Parts := [.word "sample",.dot,.word "constructor"]
def speciesKey : Parts := [.word "Symbol",.dot,.word "species"]
def species : Parts := ctor ++ [.lb] ++ speciesKey ++ [.rb]
def box : Parts := ctor ++ [.eq,.lc,.rc,.semi]
def builder : Parts := [.word "Object",.dot,.word "defineProperty",.lp]

def define (site : Site) (abrupt : Bool) : Tokens → Option Tokens := fun t => do
  let target : Parts := match site with
    | .own => [.word "sample",.comma,.str (ascii "constructor")]
    | .inherited => [.word "TA",.dot,.word "prototype",.comma,.str (ascii "constructor")]
    | .species => ctor ++ [.comma] ++ speciesKey
  let t ← take (builder ++ target ++ [.comma,.lc,.word "get",.colon] ++ simple) t
  if abrupt then
    let (.throwTest,t) ← ret false t | none
    return ← take [.rc,.rp,.semi] t
  let t ← TypedCallback.Read.increment "calls" t
  take [.rc,.rc,.rp,.semi] t

def input : Reader Input := fun t => do
  let (f,t) ← family t
  let (xs,t) ← named f "sample" t
  return (⟨f,xs⟩,t)

def literal : Reader Datum := fun t => do
  let (.give x,t) ← ret false (← take simple t) | none
  return (x,t)

def fn (name : Option Datum) : Reader Datum := fun t => do
  if let some t := take [.word "callbackfn"] t then return (← name,t)
  literal t

def op (name : Option Datum) : Reader Op := fun t => do
  let (s,t) ← word (← take [.word "sample",.dot] t)
  let t ← take [.lp] t
  match s with
  | "slice" => return (.slice,← take [.rp,.semi] t)
  | "subarray" => return (.subarray,← take [.decimal 0,.rp,.semi] t)
  | "map" | "filter" =>
    let (d,t) ← fn name t
    return (if s == "map" then .map d else .filter d,← take [.rp,.semi] t)
  | _ => none

def problem : Reader Failure := fun t => do
  if let some t := take (raises "TypeError") t then return (.typeError,t)
  return (.testError,← take (raises "Test262Error") t)

def assertion (name : Option Datum) : Reader (Op × Failure) := fun t => do
  let (bad,t) ← problem t
  let (x,t) ← op name t
  return ((x,bad),← finish (← take [.rc] t))

def literalValue : Reader V := fun t => do
  if let some t := take [.word "Symbol",.lp] t then
    let (_,t) ← text t
    return (.symbol 3,← take [.rp] t)
  let (d,t) ← datum t
  return (.primitive d,t)

def value (site : Site) (ctorName : Bool) : Reader V := fun t => do
  if site = .species then
    if let some t := take [.lc,.rc] t then return (.object 16,t)
    if let some t := take [.word "Array"] t then return (.object 6,t)
    if ctorName then
      if let some t := take [.word "ctor"] t then return (.object 7,t)
    if let some t := take (simple ++ [.word "return",.word "new",.word "TA",.lp,
        .rp,.semi,.rc]) t then return (.object 8,t)
  literalValue t

def write (site : Site) (ctorName : Bool) : Reader Edit := fun t => do
  let left := if site = .species then species else ctor
  let (v,t) ← value site ctorName (← take (left ++ [.eq]) t)
  return (.write site v,← take [.semi] t)

def endAll := take [.rc,.rp,.semi]
def endPass := take [.rc,.comma,.word "null",.comma,.lb,.str (ascii "passthrough"),.rb,.rp,.semi]

end Read
end JsProof.Test262.TypedSpecies
