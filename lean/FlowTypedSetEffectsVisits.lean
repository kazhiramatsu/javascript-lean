import FlowTypedSetEffectsPort
import FlowTypedSetStoreBuilds

/-! Each helper callback replays its own typed-array allocation and
the complete sequence of successful edits. A detached view runs the three
post-call getters with their original receiver. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSetEffectsComposition
open TypedSetEffects hiding Trace
open Objects.TypedArrays (Element)
open Objects.TypedArrays.Transfer (End)
open TypedArrayFamily (Family Factory Features)
open Flow.Linear (Code machine expansion effect sequence fetch require)
open DataViewFlow (Trace)
open GeneratorMeta (V)
open Values (Datum)
open TypedSetGate.Id (first obj thrower)
open Objects.Assign (indexKey)
variable {h t : Memory} {p : TypedSetEffects.Program} {cut : Bool}
  {f : Factory} {e : Element} {z : End State}
open TypedSetStoreComposition (buildBoth both_iff)
open TypedArrayFactoryComposition (detachView release)
open TypedSetGateComposition (Linked)
open TypedArrayStates (target)
open TypedArrayBrandComposition (method method_iff)
open Objects.TypedArrays.Species (number)
open TypedStaticStore (layout)
open TypedArrayFamily (Visits)
open TypedTransferPlans (each)
variable {fs : List Factory} {half : Bool}

def Extra (p : TypedSetEffects.Program) (z : End State) (f : Factory) (e : Element) :=
  let l := layout p.initial.length e f
  let store := l.store .detached
  TypedSetStore.Representative (ops p) p.initial.length e f ∧
  (∀ cap, Linked l cap) ∧
  (z.heap.extra.detached = true →
    Trace (detachView l) (.live (p.initial.length*e.bytes)) () .detached ∧
    Trace (method target [] .byteLength) store (.returned (number 0)) store ∧
    Trace (method target [] .byteOffset) store (.returned (number 0)) store ∧
    Trace (method target [] .length) store (.returned (number 0)) store)

theorem row_iff :
    (Trace (buildBoth p.initial z.heap.extra.edits e f) () () () ∧ Extra p z f e) ↔
      Concrete p z e f := by
  constructor
  · rintro ⟨stored,view,lookup,post⟩
    refine ⟨view,both_iff.mp ⟨stored,lookup⟩,?_⟩
    intro detached
    obtain ⟨gone,bytes,offset,len⟩ := post detached
    exact ⟨(release.mp gone).1,(method_iff.mp bytes).1,(method_iff.mp offset).1,
      (method_iff.mp len).1⟩
  · intro ok
    obtain ⟨stored,lookup⟩ := both_iff.mpr ok.transfer
    refine ⟨stored,ok.receiver,lookup,?_⟩
    intro detached
    obtain ⟨gone,bytes,offset,len⟩ := ok.post detached
    exact ⟨release.mpr ⟨gone,rfl⟩,method_iff.mpr ⟨bytes,rfl⟩,method_iff.mpr ⟨offset,rfl⟩,
      method_iff.mpr ⟨len,rfl⟩⟩

def Batch (p : TypedSetEffects.Program) (z : End State) (half : Bool) (fs : List Factory) :=
  let kinds := p.family.elements half
  Trace (TypedArrayVisits.table (fun f e => buildBoth p.initial z.heap.extra.edits e f) kinds fs)
    () (TypedArrayVisits.expected kinds fs) () ∧
  ∀ f ∈ fs, ∀ e ∈ kinds, Extra p z f e

theorem batch_iff : Batch p z half fs ↔ All p z half fs := by
  have loop : All p z half fs ↔ ∀ f ∈ fs, Visits (Concrete p z · f) (p.family.elements half) := by
    apply each .done _ fs
    intro x xs
    exact ⟨fun h => by cases h with | next a b => exact ⟨a,b⟩,fun h => .next h.1 h.2⟩
  unfold Batch
  dsimp only
  rw [loop,TypedArrayVisits.all_steps]
  constructor
  · rintro ⟨ran,extra⟩ f m
    exact TypedArrayFamily.visits_iff.mpr fun e n => row_iff.mp ⟨ran f m e n,extra f m e n⟩
  · intro ok
    have all := fun f m e n => row_iff.mpr (TypedArrayFamily.visits_iff.mp (ok f m) e n)
    exact ⟨fun f m e n => (all f m e n).1,fun f m e n => (all f m e n).2⟩

end JsProof.Test262.TypedSetEffectsComposition
