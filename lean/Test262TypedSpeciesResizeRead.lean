import Test262TypedSpecies
import ObjectResizableView

/-!
Parse the order of the resize relative to the two ordinary assignments.
The test passes the helper a one-parameter callback, constructs the
source directly and explicitly restricts the factory to passthrough.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSpeciesResize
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

abbrev Tokens := Lex.Tokens
def lexAll := TypedSpecies.lexAll

inductive Method where
  | map | filter | slice
  deriving Repr, Lean.ToExpr

def Method.action : Method → TypedSpecies.Op
  | .map => .map .undef
  | .filter => .filter (.flag true)
  | .slice => .slice

structure Program where
  group : Family
  count : Nat
  bytes : Nat
  limit : Nat
  before : Bool
  method : Method
  deriving Repr, Lean.ToExpr

def Program.source (p : Program) : Input :=
  ⟨p.group,List.replicate p.count (TypedCallback.FamilyZero p.group)⟩

namespace Read

def direct : Reader Family := fun t => do
  let (s,t) ← word t
  let f ← match s with
    | "testWithTypedArrayConstructors" => some Family.numeric
    | "testWithBigIntTypedArrayConstructors" => some Family.big
    | _ => none
  return (f,← take [.lp,.word "function",.lp,.word "TA",.rp,.lc] t)

def source : Reader Nat := fun t => do
  let (s,t) ← word t
  guard (s == "var" || s == "const")
  let (n,t) ← nat (← take [.word "sample",.eq,.word "new",.word "TA",.lp] t)
  return (n,← take [.rp,.semi] t)

def block : Reader (Nat × Nat) := fun t => do
  let (n,t) ← nat (← take [.word "const",.word "rab",.eq,.word "new",.word "ArrayBuffer",.lp] t)
  let (m,t) ← nat (← take [.comma,.lc,.word "maxByteLength",.colon] t)
  let t ← take [.rc,.rp,.semi,.word "const",.word "lengthTracking",.eq,
    .word "new",.word "TA",.lp,.word "rab",.rp,.semi] t
  return ((n,m),t)

def resize := take [.word "rab",.dot,.word "resize",.lp,.decimal 0,.rp,.semi]

def install := take (box ++ species ++ [.eq,.word "function",.lp,.rp,.lc,
  .word "return",.word "lengthTracking",.semi,.rc,.semi])

def order : Reader Bool := fun t => do
  if let some t := resize t then return (true,← install t)
  return (false,← resize (← install t))

def attempt : Reader Method := fun t => do
  let t ← take (raises "TypeError" ++ [.word "sample",.dot]) t
  let (name,t) ← word t
  let (op,t) ← match name with
    | "map" => do
      pure (Method.map,← take [.lp,.lp,.rp,.arrow,.lc,.rc] t)
    | "filter" => do
      pure (Method.filter,← take [.lp,.lp,.rp,.arrow,.lc,.word "return",
        .word "true",.semi,.rc] t)
    | "slice" => do pure (Method.slice,← take [.lp] t)
    | _ => none
  return (op,← finish (← take [.rp,.semi,.rc] t))

end Read

def parse (t : Tokens) : Option Program := do
  let (f,t) ← Read.direct t
  let (n,t) ← Read.source t
  let ((count,lim),t) ← Read.block t
  let (before,t) ← Read.order t
  let (op,t) ← Read.attempt t
  let [] ← endPass t | none
  return ⟨f,n,count,lim,before,op⟩

def verify (p : Program) :=
  p.source.valid && decide (p.bytes ≤ p.limit ∧ 0 < p.count) &&
    decide (request p.source false p.method.action = some (.size p.count))
end JsProof.Test262.TypedSpeciesResize
