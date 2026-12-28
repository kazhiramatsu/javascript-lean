import Test262TypedSpeciesIdentityWindow
import Test262TypedSpeciesRegionArgsRead

/-!
Read two disjoint constructor patterns. One returns an existing
typed array. The other allocates a new view and increments a counter.
All identity checks and expected elements are read independently.
A literal in compareArray is compared as written, without coercion.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSpeciesIdentity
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
open TypedArrays (Witness)
open TypedSpecies (Input Memory Edit Site Failure Changed Began Complete request kept
  sourceBuffer outputBuffer resultId original selection initial)
open TypedSpecies.Read (ctor box species define input literal endAll endPass)
open TypedArrays.Species (Sufficient)
open TypedSpecies (customId symbol)
open TypedArraySetup (tracks)
open TypedArrays.Species (number)
open TypedSpeciesRegionArgs (capture stored installed)
open TypedSpeciesDefault (fresh fresh_length emit produced transferable Writes returned)
open DataViews (Bytes zeros)
open TypedSpeciesCount (Operation Body Applied image computed collected Collected Created
  callArgs map_length blank Copied copyWindow copied)
open TypedArrayIndex (Filled exactCell)
open TypedSpeciesRegionArgs (sliced sliced_length)

abbrev Tokens := Lex.Tokens
def lexAll := TypedSpecies.lexAll

inductive Destination where
  | counted (calls : Nat)
  | existing (cells : Column)
  deriving Repr, Lean.ToExpr

inductive Task where
  | callback (dst : Destination) (mapping : Bool) (fn : Body)
  | window (dst : Destination) (shared : Bool)
  deriving Repr, Lean.ToExpr

structure Program where
  source : Input
  task : Task
  expected : Column
  deriving Repr, Lean.ToExpr

def baseKind : Family → Element
  | .big => .bigInt64
  | _ => .int8

def alternate : Family → Element
  | .big => .bigUint64
  | _ => .int16

def different (family : Family) (k : Element) : Element :=
  let address := TypedArrayFamily.address .constructor
  if address k = address (baseKind family) then alternate family else baseKind family

def select (mapping : Bool) (fn : Body) : Operation :=
  if mapping then .mapping fn else .keeping fn

namespace Read

open TypedSpeciesCount.Read (strictEqual callback asserts)
open TypedCallback.Read (increment)
open TypedSpeciesRegionArgs.Read (params)

def column (f : Family) : Nat → Reader Column
  | 0,_ => none
  | steps+1,t => do
    if let some t := take [.rb] t then return ([],t)
    let (d,t) ← datum t
    guard (compatible f d)
    if let some t := take [.rb] t then return ([d],t)
    let (xs,t) ← column f steps (← take [.comma] t)
    return (d::xs,t)

def final (f : Family) (t : Tokens) : Option Column := do
  let t ← take [.word "assert",.lp,.word "compareArray",.lp,.word "result",.comma,.lb] t
  let (xs,t) ← column f 16 t
  let [] ← endAll (← finish (← take [.rp] t)) | none
  return xs

def result : Parts := [.word "result",.eq,.word "sample",.dot]

def sameResult (t : Tokens) : Option Tokens := do
  finish (← take (TypedCallback.Read.same ++ [Atom.word "result",.comma,.word "other"]) t)

def callbacks : Reader (Bool × Body) := fun t => do
  let (name,t) ← word (← take result t)
  guard (name == "map" || name == "filter")
  let (body,t) ← callback (← take [.lp] t)
  return ((name == "map",body),← take [.rp,.semi] t)

def window (share : Bool) :=
  result ++ [.word (if share then "subarray" else "slice"),.lp]

def freshData : Reader Task := fun t => do
  let t ← take ([.word "other",.comma,.word "result",.semi] ++ box ++ species ++
    [.eq,.word "function",.lp]) t
  let (argument,t) ← word t
  guard (argument == "captured" || argument == "len")
  let t ← increment "calls" (← take [.rp,.lc] t)
  let t ← take [.word "other",.eq,.word "new",.word "TA",.lp,.word argument,.rp,.semi,
    .word "return",.word "other",.semi,.rc,.semi] t
  let ((mapping,body),t) ← callbacks t
  let (n,t) ← asserts [.word "calls"] t
  return (.callback (.counted n) mapping body,← sameResult t)

def freshRange (shared : Bool) : Reader Task := fun t => do
  let names := if shared then params else [Atom.lp,.word "count",.rp]
  let t ← take ([.word "result",.semi] ++ box ++ species ++
    [.eq,.word "function"] ++ names ++ [.lc]) t
  let t ← increment "calls" t
  let t ← take ([.word "return",.word "new",.word "TA"] ++ names ++
    [.semi,.rc,.semi] ++ window shared ++ [.decimal 1,.rp,.semi]) t
  let (n,t) ← asserts [.word "calls"] t
  return (.window (.counted n) shared,t)

def existing (f : Family) (name : String) : Reader Column := fun t => do
  let (xs,t) ← column f 16 (← take (binding "other" ++ [.word "new",.word name,.lp,.lb]) t)
  let t ← take ([.rp,.semi,.word "var",.word "result",.semi] ++ box ++ species ++ [.eq] ++
    simple ++ [.word "return",.word "other",.semi,.rc,.semi]) t
  return (xs,t)

def oldData (f : Family) : Reader Task := fun t => do
  let t ← strictEqual (← take (binding "otherTA" ++ [.word "TA"]) t)
  let t ← take [.word (baseKind f).name,.word "?",.word (alternate f).name,.colon,
    .word (baseKind f).name,.semi] t
  let (xs,t) ← existing f "otherTA" t
  let ((mapping,body),t) ← callbacks t
  return (.callback (.existing xs) mapping body,← sameResult t)

def oldRange (f : Family) : Reader Task := fun t => do
  let (xs,t) ← existing f (baseKind f).name t
  let args : Parts := [.decimal 0,.comma,.decimal 0,.rp,.semi]
  if let some t := take (window true ++ args) t then
    return (.window (.existing xs) true,← sameResult t)
  return (.window (.existing xs) false,← sameResult (← take (window false ++ args) t))

def task (f : Family) : Reader Task := fun t => do
  if let some t := take (binding "calls" ++ [.decimal 0,.semi,.word "var"]) t then
    freshData t <|> freshRange true t <|> freshRange false t
  else oldData f t <|> oldRange f t

end Read

def parse (t : Tokens) : Option Program := do
  let (a,t) ← input t
  let (task,t) ← Read.task a.family t
  return ⟨a,task,← Read.final a.family t⟩
end JsProof.Test262.TypedSpeciesIdentity
