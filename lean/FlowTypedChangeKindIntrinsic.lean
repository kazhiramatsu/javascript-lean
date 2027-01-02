import FlowTypedChangeKindShadow
import FlowTypedArrayConcreteCreate
import FlowTypedArrayFactoryView
import FlowTypedSameStorage
import FlowClassLineage

/-! Retain the receiver's whole edited memory across the intrinsic call.
Construct the concrete instance in the allocation projection, then
check the parent in every boxing realm. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedChangeKindComposition
open TypedChangeKind
open TypedArrayFamily (Family Factory Features address)
open TypedSpecies (State Memory symbol customId resultId call)
open Objects.SpeciesConstructor (ctorKey)
open Objects.TypedArrays (Element)
open Flow.Linear (Code)
open DataViewFlow (Trace)
variable {o : Override} {e : Element} {f : Factory} {le : Bool}
  {h : Memory} {n : Nat} {r : TypedChange.Row}
open TypedArrayInstances (initial created)
open TypedSpeciesDefault (fresh)
open Flow.PrototypeGraph (objectGet object_effect)

def Prototype (e : Element) (h : Memory) (n : Nat) :=
  Trace (TypedArrayFactoryComposition.prototype e) () () () ∧
  (∀ fb, Trace (TypedArrayConcreteComposition.create fb e n) initial ()
    (initial.withArray e n)) ∧
  Trace (TypedStorage.create e n) h (.normal (fresh e n)) h ∧
  (created e).prototype = some (address .prototype e) ∧
  (∀ r : Objects.Boxing.Realm State, Trace (objectGet r (.object resultId)) h
    (.normal (.object 1)) h) ∧
  (created e).prototype ≠ some (address .prototype (different e))

theorem prototype_iff : Prototype e h n ↔ SamePrototype e h n := by
  rw [Prototype,TypedArrayFactoryComposition.prototype_iff,TypedStorage.create_iff]
  constructor
  · rintro ⟨a,b,c,d,g,j⟩
    have run := Flow.VM.execution_iff.mp (b fun _ _ _ s => (.typeError,s))
    refine ⟨a,(TypedArrayConcreteComposition.create_iff.mp run).1,c,d,?_,j⟩
    intro r
    rw [← object_effect]
    exact Flow.Linear.trace_iff.mp (g r)
  · intro ok
    refine ⟨ok.read,fun _ => Flow.VM.execution_iff.mpr
      (TypedArrayConcreteComposition.create_iff.mpr ⟨ok.creation,rfl⟩),
      ok.intrinsicCall,ok.parent,?_,ok.excludes⟩
    intro r
    apply Flow.Linear.trace_iff.mpr
    rw [object_effect]
    exact ok.observed r

theorem silent (setup : Configured o) (result : Prototype e o.after n) :
    ∃ after, Trace (TypedStorage.create e n) o.after (.normal (fresh e n)) after ∧
      after = o.after ∧ after.extra.calls = [] :=
  ⟨o.after,result.2.2.1,rfl,setup.2.2.1⟩

end JsProof.Test262.TypedChangeKindComposition
