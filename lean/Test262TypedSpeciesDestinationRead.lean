import Test262TypedSpeciesResizeRun

/-!
The source and destination are separate tracking views with different
byte extents. The species holder is an object literal installed in a
single assignment after the second buffer is resized.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSpeciesDestination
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
open TypedSpecies (Op projected ops returned)
open Resizable (Block Resize)
open TypedArrays (View)
open TypedArrayIndex (Filled converted)
open TypedArrayResize (format codec zeroValue)
open DataViews (Bytes zeros)
open TypedSpeciesResize (stored invoked)
open TypedSpeciesResize.Read (direct)

abbrev Tokens := Lex.Tokens
def lexAll := TypedSpecies.lexAll

structure Program where
  family : Family
  size : Nat
  limit : Nat
  output : Nat
  maximum : Nat
  method : TypedSpeciesResize.Method
  deriving Repr, Lean.ToExpr

def Program.count (p : Program) (k : Element) := p.size / k.bytes
def zero (k : Element) : Datum := if (format k).big then .big 0 else .number .posZero
def Program.source (p : Program) (k : Element) : Input :=
  ⟨p.family,List.replicate (p.count k) (zero k)⟩
def Program.destination (p : Program) (k : Element) : TypedSpeciesResize.Program :=
  ⟨p.family,p.count k,p.output,p.maximum,true,p.method⟩

namespace Read

def view (buffer name : String) : Reader (Nat × Nat) := fun t => do
  let (n,t) ← nat (← take [.word "const",.word buffer,.eq,.word "new",.word "ArrayBuffer",.lp] t)
  let (m,t) ← nat (← take [.comma,.lc,.word "maxByteLength",.colon] t)
  let t ← take [.rc,.rp,.semi,.word "const",.word name,.eq,.word "new",.word "TA",.lp,
    .word buffer,.rp,.semi] t
  return ((n,m),t)

def assign (t : Tokens) : Option Tokens := do
  let t ← take [.word "rab2",.dot,.word "resize",.lp,.decimal 0,.rp,.semi] t
  take ([.word "ta",.dot,.word "constructor",.eq,.lc,.lb] ++ TypedSpecies.Read.speciesKey ++
    [.rb,.colon] ++ simple ++ [.word "return",.word "lengthTracking",.semi,.rc,.rc,.semi]) t

def attempt : Reader TypedSpeciesResize.Method := fun t => do
  let (name,t) ← word (← take (raises "TypeError" ++ [.word "ta",.dot]) t)
  let t ← take [.lp] t
  let (m,t) ← match name with
    | "filter" => do pure (TypedSpeciesResize.Method.filter,← take [.lp,.rp,.arrow,.word "true"] t)
    | "map" => do pure (TypedSpeciesResize.Method.map,← take [.lp,.rp,.arrow,.lc,.rc] t)
    | "slice" => some (TypedSpeciesResize.Method.slice,t)
    | _ => none
  return (m,← finish (← take [.rp,.semi,.rc] t))

end Read

def parse (t : Tokens) : Option Program := do
  let (family,t) ← direct t
  let ((n,m),t) ← Read.view "rab1" "ta" t
  let ((size,limit),t) ← Read.view "rab2" "lengthTracking" t
  let (op,t) ← Read.attempt (← Read.assign t)
  let [] ← endPass t | none
  return ⟨family,n,m,size,limit,op⟩

def Program.check (p : Program) (k : Element) :=
  let a := p.source k
  a.valid && decide (0 < p.count k ∧ p.count k * k.bytes = p.size) &&
    decide (request a true p.method.action = some (.size (p.count k)))

def verify (p : Program) :=
  decide (p.size ≤ p.limit ∧ p.output ≤ p.maximum) &&
    (p.family.elements true).all p.check
end JsProof.Test262.TypedSpeciesDestination
