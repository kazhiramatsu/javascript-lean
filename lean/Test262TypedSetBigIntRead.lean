import Test262TypedSetBigIntSyntax

/-!
The no-helper program chooses its actual constructor from the source.
Require a dense list of BigInts and all result cells in order.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSetBigInt
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArraySetup (factories)
open TypedArrayStates (Layout targetId target bufferId)
open TypedArrayIndex (Sample Prepared)
open ByteConversions (Column atIndex)
open KeyedTable.Read (take word text datum Reader)
open Assignments (ascii)
open TypedCallback (Parts)
open TypedCallback.Read (binding raises simple same finish nat increment)
open TypedArrays.Transfer (Context End Ops Runs Status Info Phase)

open Assign (lengthKey indexKey)

open TypedSetGate (Lookup lookup)
open TypedArraySetup (Request Detached)
open TypedArrays.Transfer (branded inspect inspect_iff)
open TypedArrays (Capacity Slots Observe)
open TypedSetStore (Edit Edits image Hooks Concrete Representative)
open TypedStaticStore (record)
open TypedSetGate (isBig)
open TypedSetGate.Read (create literal endOf)

open TypedSetPrimitive (State Memory)
open TypedColumn (lane)

namespace Read

def isLiteral : Datum → Bool
  | .big _ => true
  | _ => false

def width : Tokens → Option (Element × Program) := fun t => do
  let (xs,t) ← literal 11 (← take (binding "vals" ++ [.lb]) t)
  guard (!xs.isEmpty && xs.all isLiteral)
  let (ctor,t) ← word (← take ([.semi] ++ binding "typedArray" ++ [.word "new"]) t)
  let kind ← match ctor with
    | "BigInt64Array" => some Element.bigInt64
    | "BigUint64Array" => some Element.bigUint64
    | _ => none
  let t ← take ([.lp,.word "vals",.dot,.word "length",.rp,.semi] ++ openSet ++
    [.word "vals",.rp,.semi]) t
  let (result,[]) ← tests 0 xs.length t | none
  return (kind,⟨xs.length,[.set (xs.map Objects.Value.primitive) (.values result)]⟩)

end Read
end JsProof.Test262.TypedSetBigInt
