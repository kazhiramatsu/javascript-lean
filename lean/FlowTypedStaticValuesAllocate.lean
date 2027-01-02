import FlowTypedStaticValuesColumn
import FlowTypedCallbackInit

/-! The receiver view is constructed and validated before checking
its length getter and zero-initialized storage. The empty fill preserves
the original byte function, as required by the inductive relation. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedStaticValuesComposition
open TypedStaticValues
open Objects.TypedArrays.Static (End)
open Objects.TypedArrays (Element)
open Objects.DataViews (Encoding History Admits)
open TypedArrayStates (target targetId)
open TypedArrayFamily (Factory Features)
open Flow.Linear (Code machine expansion effect sequence fetch require require_iff isolate isolate_iff)
open Flow (Runs)
open DataViewFlow (Trace)
open GeneratorMeta (V key)
open ByteConversions (Column atIndex)
open TypedArrayFactoryComposition (followed required build build_iff)
variable {b : Batch} {h : Memory} {e : Element} {z : End TypedStaticValues.State}
  {xs ys : Column} {p : TypedStaticValues.Program} {le : Bool} {f : Factory}
open Objects.DataViews (Bytes zeros)
open Objects.TypedArrays (Witness validate)
open Objects.TypedArrays.Species (number)
open TypedFill (fill Same canonical filled filled_image)
open TypedCtorNewComposition (inherited inherited_iff expect expect_iff)
variable {w : Witness} {s t : Bytes}

def Filled (w : Witness) (le : Bool) (i : Nat) (xs : Column) (s t : Bytes) :=
  ∃ u, Trace (fill w le i xs) s () u ∧ Same u t ∧ (xs = [] → t = u)

theorem filled_iff {i : Nat} : Filled w le i xs s t ↔ TypedArrayIndex.Filled w le i xs s t := by
  constructor
  · rintro ⟨u,ran,same,empty⟩
    exact filled_image (filled ran) same empty
  · intro ok
    obtain ⟨u,ran,same⟩ := canonical ok
    refine ⟨u,ran,same,?_⟩
    intro empty
    have made := filled ran
    rw [empty] at ok made
    cases ok
    cases made
    rfl

def receiver (b : Batch) (h : Memory) (e : Element) : Code Unit Unit :=
  (build (q b) e .passthrough).bind fun view =>
    require (validate ((ops b e).slots h) ((ops b e).load h) target = .normal view) <|
      inherited (layout b e) ((q b).capacity e) .length (number b.input.size)

theorem receiver_iff :
    Trace (receiver b h e) () () () ↔
      TypedArraySetup.Built (q b) e .passthrough ∧
      validate ((ops b e).slots h) ((ops b e).load h) target = .normal (receipt b e) ∧
      TypedCtorNew.Access (layout b e) ((q b).capacity e) .length (number b.input.size) := by
  rw [receiver,Trace,Flow.VM.execution_iff,Runs.bind_iff]
  have length := inherited_iff (v:=number b.input.size)
    (TypedCtorNew.lengths (layout b e) ((q b).capacity e)).1
  constructor
  · rintro ⟨v,⟨⟩,built,body⟩
    obtain ⟨ok,rfl⟩ := build_iff.mp (Flow.VM.execution_iff.mpr built)
    obtain ⟨valid,read⟩ := require_iff.mp body
    exact ⟨ok,valid,length.mp (Flow.VM.execution_iff.mpr read)⟩
  · rintro ⟨ok,valid,read⟩
    exact ⟨receipt b e,(),Flow.VM.execution_iff.mp (build_iff.mpr ⟨ok,rfl⟩),
      require_iff.mpr ⟨valid,Flow.VM.execution_iff.mp (length.mpr read)⟩⟩

def Allocated (b : Batch) (h : Memory) (e : Element) :=
  Trace (receiver b h e) () () () ∧ ∀ le,
    Filled (receipt b e) le 0 (List.replicate b.input.size (TypedSpeciesDestination.zero e))
      zeros zeros

theorem allocated_iff : Allocated b h e ↔ allocated b h e := by
  rw [Allocated,receiver_iff]
  exact ⟨fun ⟨⟨built,valid,read⟩,clear⟩ => ⟨built,valid,read,fun le => filled_iff.mp (clear le)⟩,
    fun ⟨built,valid,read,clear⟩ => ⟨⟨built,valid,read⟩,fun le => filled_iff.mpr (clear le)⟩⟩

end JsProof.Test262.TypedStaticValuesComposition
