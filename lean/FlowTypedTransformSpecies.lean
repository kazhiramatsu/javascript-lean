import FlowTypedTransformCall
import FlowTypedProjectionShape

/-! Preserve observable expansion keys only on the source. The new
view observes a species call, constructor identity, instanceof, and
the two prototype links in the post-construction heap. -/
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
open TypedTransform.Projection
open TypedProjectionComposition (Write write_iff choose_iff identifies_iff instance_iff parents_iff)
open GeneratorMeta (num)
open TypedSpecies (resultId)
open TypedSpeciesComposition (allocate allocate_iff)
open TypedSetStoreComposition (assertResult assert_iff)
variable {extra : Bool}

def Tagged (q : Trial) :=
  q.extra = true → Write Projection.start foo (num 42) middle ∧
    Write middle bar (num 1) (before true)

theorem tagged_iff : Tagged q ↔ TypedTransform.Tagged q :=
  ⟨fun h extra => ⟨write_iff.mp (h extra).1,write_iff.mp (h extra).2⟩,
    fun h extra => ⟨write_iff.mpr (h extra).1,write_iff.mpr (h extra).2⟩⟩

def Shape (extra : Bool) :=
  TypedProjectionComposition.Checked (before extra) (after extra) ∧
  ((after extra).node resultId = some plain ∧ plain.own foo = none ∧ plain.own bar = none) ∧
  (extra = true → (after extra).node 0 = some second ∧
    second.own foo = some (.fresh (num 42)) ∧ second.own bar = some (.fresh (num 1)))

theorem shape_iff : Shape extra ↔ SameKind extra := by
  constructor
  · rintro ⟨obs,own,keep⟩
    exact ⟨choose_iff.mp obs.selected,obs.events,identifies_iff.mp obs.src,identifies_iff.mp obs.dst,
      instance_iff.mp obs.instanceOf,parents_iff.mp obs.parents,own,keep⟩
  · intro old
    exact ⟨⟨choose_iff.mpr old.selected,old.events,identifies_iff.mpr old.src,identifies_iff.mpr old.dest,
      instance_iff.mpr old.instanceOf,parents_iff.mpr old.parent⟩,old.own,old.retained⟩

def produce (w : Witness) (n : Nat) : Code TypedSpecies.Memory Unit :=
  let dst := fresh w.view.element n
  assertResult (allocate 2 (.size n) dst id (source w)) (.normal dst)

theorem produce_iff : Trace (produce w n) (before extra) () (after extra) ↔ Creates w extra n := by
  rw [produce]
  dsimp only
  rw [assert_iff,Trace,Flow.VM.execution_iff,allocate_iff]
  exact ⟨fun made => ⟨same_kind extra,made,.size⟩,fun c => c.2.1⟩

end JsProof.Test262.TypedTransformComposition
