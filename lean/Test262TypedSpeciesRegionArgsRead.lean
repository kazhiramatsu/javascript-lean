import Test262TypedSpeciesRegionArgsCapture

/-!
Retain the source's fixed-window length assertion independently from
the input. Accept only a begin of 1 and a missing end. Neither an
explicit undefined nor a rewritten arguments array is treated as an
observation of the actual arguments object.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSpeciesRegionArgs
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

abbrev Tokens := Lex.Tokens
def lexAll := TypedSpecies.lexAll

structure Program where
  source : Input
  expectedLength : Nat
  deriving Repr, Lean.ToExpr

namespace Read

def params : Parts :=
  [.lp,.word "buffer",.comma,.word "offset",.comma,.word "length",.rp]

def capture (t : Tokens) : Option Tokens := do
  let t ← take (binding "expectedOffset" ++ [.word "TA",.dot,.word "BYTES_PER_ELEMENT",.semi,
      .word "var",.word "result",.comma,.word "ctorThis",.semi]) t
  let t ← take (box ++ species ++ [.eq,.word "function"] ++ params ++ [.lc]) t
  let t ← take [.word "result",.eq,.word "arguments",.semi,
    .word "ctorThis",.eq,.word "this",.semi,.word "return",.word "new",.word "TA"] t
  take (params ++ [.semi,.rc,.semi]) t

def divide (t : Tokens) : Option (Nat × Tokens) := do
  let buffer : Parts := [.word "sample",.dot,.word "buffer"]
  let head : Parts := [.lb] ++ buffer ++ [.comma,.word "expectedOffset"]
  let t ← take [.word "sample",.dot,.word "subarray",.lp,.decimal 1,.rp,.semi] t
  let t ← take (binding "expectArgs" ++ buffer ++ [.dot,.word "resizable",.word "?"] ++
    head ++ [.rb,.colon] ++ head ++ [.comma]) t
  let (n,t) ← nat t
  return (n,← take [.rb,.semi] t)

def assertions (t : Tokens) : Option Tokens := do
  let t ← finish (← take [.word "assert",.dot,.word "compareArray",.lp,
    .word "result",.comma,.word "expectArgs"] t)
  let t ← finish (← take ([.word "assert",.lp,.word "ctorThis",.word "instanceof"] ++ species) t)
  endAll t

end Read

def parse (t : Tokens) : Option Program := do
  let (a,t) ← input t
  let (n,t) ← Read.divide (← Read.capture t)
  let [] ← Read.assertions t | none
  return ⟨a,n⟩

def verify (p : Program) : Bool :=
  p.source.valid && decide (p.source.cells.length = p.expectedLength + 1)
end JsProof.Test262.TypedSpeciesRegionArgs
