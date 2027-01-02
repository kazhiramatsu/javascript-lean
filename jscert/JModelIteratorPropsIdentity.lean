import JModelIteratorPropsElements

/-!
Identity is compared after reading the array back. The expected list comes from construction, while the values passed to the methods come from actual property reads.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.IteratorClients
open Test262 Objects
open GeneratorMeta (V key flag Probe ascii)
open IteratorTrace (Cell Memory Response data root arrayProto)
open IteratorPlan (iterProto iterCtor staticRead)
open IteratorProps (Site realm)
open IteratorReceipt (result result_iff)
open AsyncMachine (Ends relation)
open Flow.Linear (Code effect store store_effect store_iff store_bind store_then
  store_read store_write store_fetch store_test update_eq insist fetch emit emit_effect)

open IteratorReceipt (guardStep load step pull)
open IteratorProps (Leaf)
open IteratorStream (iteratorKey fresh)

def compare (i : ObjectId) (expected : List V) : Code Memory Unit :=
  .read fun t =>
    insist (decide (staticRead t i iteratorKey = some (.object IteratorTrace.valuesFn))) <|
      fetch (IteratorStream.readArray t i) fun observed =>
        insist (decide (observed = expected)) (visit observed)

theorem compare_eq (i : ObjectId) (expected : List V) (t : Memory) :
    result (compare i expected) t = (do
      guard (decide (staticRead t i iteratorKey = some (.object IteratorTrace.valuesFn)))
      let observed ← IteratorStream.readArray t i
      guard (decide (observed = expected))
      guard (IteratorProps.visit t observed)) := by
  rw [compare,load,guardStep,pull]
  cases IteratorStream.readArray t i with
  | none => rfl
  | some vs =>
    dsimp only [Option.bind_eq_bind,Option.bind]
    rw [guardStep,visit_eq]
    rfl

def identity (xs : List Leaf) : Code Memory Unit :=
  discover.bind fun _ =>
    method false iterProto <|
      (emit fun h => h.allocate fresh).bind fun i =>
        (elements i 0 xs).bind (compare i)

theorem identity_eq (xs : List Leaf) :
    result (identity xs) (realm false) = IteratorProps.identity xs := by
  rw [identity,step,discovery,IteratorProps.identity]
  cases IteratorProps.discover false with
  | none => rfl
  | some h =>
    dsimp only [Option.bind_eq_bind,Option.bind]
    rw [method_eq,IteratorReceipt.bind,emit_effect]
    cases IteratorProps.findMethod false h iterProto with
    | none => rfl
    | some =>
      dsimp only [Option.bind_eq_bind,Option.bind]
      rw [IteratorReceipt.bind,elements_eq]
      cases IteratorProps.elements (h.allocate fresh).1 (h.allocate fresh).2 0 xs with
      | none => rfl
      | some pair =>
        obtain ⟨vs,t⟩ := pair
        exact compare_eq _ vs t

end JsProof.JSCert.Registered.IteratorClients
