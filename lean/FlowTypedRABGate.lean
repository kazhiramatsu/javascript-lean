import FlowTypedRABCell
import FlowTypedViewValidation
import FlowTypedArrayMember
import Test262TypedRABBatchGate

/-! A borrowed method keeps the resizable view as receiver of the
inherited lookup. Validation always uses the current byte capacity. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizeAccess
open Flow.Linear (Code machine effect fetch require insist isolate sequence)
open Flow (Runs)
open Objects (ObjectId Key)
open Objects.Assign (indexKey lengthKey)
open Objects.Resizable (Block)
open Objects.TypedArrays (Element)
open Values (Datum)
open TypedArrayResize (format)
open GeneratorMeta (V num)
open IteratorResize (Buffer Region Image owner extent span)
open IteratorResizeCallback (emitted cells atIndex concrete normalize)
open IteratorResizeEdit (Memory memory fromValue base)
open ForOf.Resize (scalar conversion load)
variable {e : Element} {le big : Bool} {s t : Buffer} {r : Region} {b d : Block}
  {i n x : Nat} {v : V}
open DataViewFlow (Trace)
open TypedArrayFamily (projection address)
open Objects.TypedArrays (Witness)

def Method (e : Element) (name : String) (id : ObjectId) :=
  let h := projection e .prototype (.named name)
  let k := TypedArrayProperties.propertyKey (.named name)
  ∀ fn : Objects.Calls Unit, Trace (Flow.OrdinaryAccess.get (TypedIntrinsic.dispatch fn)
    (address .prototype e) k (.object owner) 2) h (.normal (.object id)) h

theorem method_iff {name : String} {id : ObjectId} :
    Method e name id ↔
    let h := projection e .prototype (.named name)
    let k := TypedArrayProperties.propertyKey (.named name)
    ∀ fn : Objects.Calls Unit, Objects.Get fn h (address .prototype e)
      k (.object owner) 2 (.normal (.object id),h) :=
  forall_congr' fun fn => by
    rw [Trace,Flow.VM.execution_iff,Flow.OrdinaryAccess.get_iff (TypedIntrinsic.dispatches fn),
      Objects.get_iff]

def enter (r : Region) (e : Element) (b : Block) :=
  Flow.TypedValidation.enter
    (fun id => if id = owner then some (r.view e) else none)
    (fun id => if id = 0 then .live b.size else .detached) (.object owner)

theorem enter_iff {status : Objects.Completion Witness} :
    Trace (enter r e b) () status () ↔ TypedRABBatch.validate r e b = status :=
  Flow.TypedValidation.enter_iff

end JsProof.Test262.ResizeAccess
