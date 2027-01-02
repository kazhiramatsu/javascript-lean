import FlowTypedWithEditCall
import FlowTypedWithCopy

/-! A single lane update extends a concrete byte history. Determinism
of the prefix identifies the earlier history in the readback theorem. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedWithEditComposition
open TypedWithEdit
open Objects.TypedArrays (Element Witness)
open TypedArrayFamily (Factory Features)
open Flow.Linear (Code effect require)
open GeneratorMeta (V)
open DataViewFlow (Trace)
variable {p : TypedWithEdit.Program} {e : Element} {f : Factory} {le : Bool}
  {k : Nat} {prior log : Objects.DataViews.History}
open TypedSetStoreComposition (replay replay_iff step_iff)
open TypedSetStore (Edit Edits)
open ByteConversions (Column)
open TypedColumnPlans (lane)
open TypedWithComposition (one_iff Produced produced_iff)
open Objects.DataViews (Admits)
variable {xs : Column} {w : Witness} {a : Edit} {es : Edits}

def Update (w : Witness) (le : Bool) (xs : Column) (es : Edits) (a : Edit)
    (prior log : Objects.DataViews.History) :=
  Trace (replay w le xs es) [] () prior ∧ a.index < xs.length ∧
    Trace (lane w le a.index a.scalar) prior a.value log

theorem update_iff : Update w le xs es a prior log ↔ TypedMutation.Changed w le xs es a prior log := by
  constructor
  · rintro ⟨old,fits,later⟩
    have done := (step_iff (a:=a)).mpr ⟨prior,old,fits,one_iff.mp later⟩
    obtain ⟨before,ok⟩ := TypedMutation.change (replay_iff.mp done)
    have restored := replay_iff.mpr ok.before
    have same := (Flow.VM.execution_iff.mp old).deterministic (Flow.VM.execution_iff.mp restored)
    exact same.2.symm ▸ ok
  · intro proof
    exact ⟨replay_iff.mpr proof.before,by rw [← TypedSetStore.size xs es]; exact proof.in_bounds,
      one_iff.mpr proof.write⟩

def Run (p : TypedWithEdit.Program) (k : Nat) (e : Element) (f : Factory) (le : Bool)
    (prior log : Objects.DataViews.History) :=
  Update (original p e f) le p.initial [] p.edit prior log ∧
  TypedSearch.KeyProof p.write ∧
  TypedArrayIndex.Valid (original p e f) (.ofNat p.write) p.write ∧
  ∀ pick, Admits pick log →
    let a := TypedArrayIndex.Snapshot.mk (original p e f) le (Objects.DataViews.replay pick log)
    TypedStorage.Image a p.final ∧ Produced a p.initial.length k p.replacement p.result

theorem run_iff : Run p k e f le prior log ↔ TypedWithEdit.Run p k e f le prior log := by
  rw [Run,update_iff]
  constructor
  · rintro ⟨changed,key,location,all⟩
    exact ⟨changed,key,location,fun pick ok =>
      ⟨TypedStorage.image_iff.mp (all pick ok).1,produced_iff.mp (all pick ok).2⟩⟩
  · intro old
    exact ⟨old.changed,old.key,old.location,fun pick ok =>
      ⟨TypedStorage.image_iff.mpr (old.returned pick ok).1,produced_iff.mpr (old.returned pick ok).2⟩⟩

end JsProof.Test262.TypedWithEditComposition
