import FlowTypedTransformCall
import FlowTypedArrayConcreteGetter

/-! Both the source and destination are accessed through the same
combined brand store. The inherited accessor receives the selected
object, preserving distinct source and destination buffer identities. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedTransformComposition
open TypedTransform
open GeneratorMeta (V flag)
open Values (Datum)
open TypedArrayStates (Layout target targetId callbackId)
open TypedArrayFamily (Family Factory Features)
open TypedArrayIndex (Snapshot)
open Objects.TypedArrays (Element Witness)
open Objects.DataViews (Bytes History)
open ByteConversions (Column)
open TypedSpeciesDefault (fresh)
open Flow.Linear (Code effect require require_iff ask ask_iff)
open Flow (Runs)
open DataViewFlow (Trace)
variable {q : Trial} {b : TypedTransform.Body} {xs ys : Column}
  {e : Element} {le : Bool} {f : Factory} {mem : Bytes} {l : Layout} {n : Nat}
  {a : Snapshot} {x y : Datum} {v : V} {i : Nat} {s t : Objects.DataViews.History} {w : Witness}
  {mapped : Bool} {area : Area} {p : TypedTransform.Program}
open TypedArrayFamily (projection address)
open TypedArrayStates (bufferId)
open TypedArrayInstances (Getter)
open TypedArrayConcreteComposition (perform dispatch)
variable {id cap : Nat} {g : Getter}

def GetterRead (l : Layout) (cap n id : Nat) (g : Getter) (v : V) :=
  let h := projection l.kind .prototype g.key
  let k := TypedArrayProperties.propertyKey g.key
  ∀ call : Objects.Calls Unit, Trace
    (Flow.OrdinaryAccess.get (perform (store l cap n) call)
      (address .prototype l.kind) k (.object id) 2) h (.normal v) h

theorem getter_iff : GetterRead l cap n id g v ↔ Access l cap n id g v := by
  rw [GetterRead,Access]
  refine forall_congr' fun call => ?_
  rw [Trace,Flow.VM.execution_iff,Flow.OrdinaryAccess.get_iff
    (dispatch (store l cap n) call),Objects.get_iff]

def Results (l : Layout) (cap n : Nat) :=
  (targetId ≠ destId ∧ bufferId ≠ destBuf) ∧
  ((l.store (.live cap)).node destBuf = none ∧ (l.store (.live cap)).node destId = none) ∧
  GetterRead l cap n targetId .buffer (.object bufferId) ∧
  GetterRead l cap n destId .buffer (.object destBuf) ∧
  GetterRead l cap n destId .length (TypedArrayBrands.number n)

theorem results_iff : Results l cap n ↔ Accessed l cap n := by
  rw [Results,getter_iff,getter_iff,getter_iff]
  exact ⟨fun ⟨distinct,prior,src,dst,len⟩ => ⟨distinct,prior,src,dst,len⟩,
    fun old => ⟨old.fresh,old.prior,old.input,old.result,old.length⟩⟩

end JsProof.Test262.TypedTransformComposition
