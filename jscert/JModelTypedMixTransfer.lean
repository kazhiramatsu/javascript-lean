import JModelTypedMixAlias
import FlowTypedArrayVisitsChecks

/-!
The copy reads from the shared pre-copy image, even if an earlier
destination write overlaps the next source element. Retain the original
NaN boundary, element-kind constraints and exact indexed reads.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.TypedMixTransfer
open Test262 Objects Test262.TypedMixedSet
open Objects.TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features)
open DataViews (Bytes)
open TypedSetGate.Id (typedSrc)
open TypedSetTablesComposition (Written written_iff)
open TypedRegionComposition (construct construct_iff)
open AsyncMachine (Ends)
open Flow.Linear (Code effect)
open TypedMixAlias (Shared Seeded shared_iff seeded_iff)
open TypedSetTablesComposition (Created created_iff port models)
open TypedSetGateComposition (Linked linked_iff)
open TypedArrays.Transfer (remote)
variable {p : TypedMixedSet.Program} {e : Element} {le : Bool} {f : Factory} {t : Bytes}

def Copy (p : TypedMixedSet.Input) (e : Element) (le : Bool) (f : Factory) (last : Bytes) :=
  let a := source p e
  let b := target p e f
  Flow.TypedTransfer.Execution (port a b le) (remote a b (displacement p))
    (TypedSetTables.ops a b le) ⟨[],touched p e le⟩ .start ⟨.result,.normal,⟨[],last⟩⟩

theorem copy_iff {q : TypedMixedSet.Input} :
    Copy q e le f t ↔ TypedMixedSet.Result q e le f t :=
  Flow.TypedTransfer.execution_iff (models ..)

def Trial (p : TypedMixedSet.Program) (e : Element) (le : Bool) (f : Factory) :=
  Created .factory p.input.sample e f le (bytesOf p.input e le) ∧ Shared p.input e f ∧
  Seeded p.input e le ∧
  (∀ cap, Linked (TypedStaticStore.layout p.input.sample.length e f) cap) ∧
  nonNaN p.input e le = true ∧
  ∃ t expected, Copy p.input e le f t ∧ p.tables.observe e le = some expected ∧
    (target p.input e f).length = some expected.length ∧
    TypedStorage.Indexed (target p.input e f) le t expected

theorem trial_iff : Trial p e le f ↔ Completed p e le f := by
  constructor
  · rintro ⟨made,shared,seed,lookup,finite,t,xs,copy,observed,len,read⟩
    exact ⟨created_iff.mp made,shared_iff.mp shared,seeded_iff.mp seed,
      fun cap => linked_iff.mp (lookup cap),finite,t,xs,copy_iff.mp copy,observed,len,
      TypedStorage.indexed_iff.mp read⟩
  · intro ok
    obtain ⟨t,xs,copy,observed,len,read⟩ := ok.result
    exact ⟨created_iff.mpr ok.initial,shared_iff.mpr ok.alias,seeded_iff.mpr ok.write,
      fun cap => linked_iff.mpr (ok.lookup cap),ok.scalar,t,xs,copy_iff.mpr copy,observed,len,
      TypedStorage.indexed_iff.mpr read⟩

def checkView (p : TypedMixedSet.Program) (le : Bool) (f : Factory) (e : Element) :
    Code Unit Unit :=
  Flow.Linear.require ((source p.input e).view.buffer = (target p.input e f).view.buffer) <|
  Flow.Linear.require ((source p.input e).view.element ≠ (target p.input e f).view.element) <|
  Flow.Linear.require (nonNaN p.input e le = true) (.done ())

theorem checked (ok : Trial p e le f) : Ends (checkView p le f e) () () () := by
  obtain ⟨_,shared,_,_,finite,_⟩ := ok
  have a := shared_iff.mp shared
  rw [AsyncMachine.relation,checkView,Flow.Linear.require_iff,
    Flow.Linear.require_iff,Flow.Linear.require_iff]
  exact ⟨a.same,a.different,finite,.done⟩

theorem preserved (ok : Trial p e le f) (prior current : Bytes) :
    TypedSetTables.active (source p.input e) (target p.input e f) prior current = prior ∧
    ∃ t, Copy p.input e le f t := by
  obtain ⟨_,_,_,_,_,t,_,run,_⟩ := ok
  exact ⟨TypedMixedSet.snapshot ..,t,run⟩

end JsProof.JSCert.Registered.TypedMixTransfer
