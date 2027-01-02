import FlowTypedCtorCopyTransfer
import FlowTypedCtorNewObserve
import Test262TypedCtorCopyRun

/-! Use distinct projections for the ordinary object graph and native
slots. The copy and source variables in the graph stay distinct
throughout the getter, constructor and prototype observations. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedCtorCopyComposition
open TypedCtorCopy
open Objects.TypedArrays (Element Witness)
open Objects.TypedArrays.Copy (Path Route target geometry plan plan_iff normal)
open Objects.TypedArrays.Transfer (lane rawCopy)
open Objects.DataViews (Bytes zeros)
open TypedArrayResize (format)
open TypedFill (Same)
open TypedArrayFamily (Factory Features)
open DataViewFlow (Trace)
open Flow.Linear (Code machine expansion fetch require isolate isolate_iff)
open Flow (Runs)
variable {w dst : Witness} {le : Bool} {d e : Element} {f : Factory}
  {n i : Nat} {h k s t : Bytes} {p : TypedCtorCopy.Program}
open Objects.TypedArrays.Construction (Initialized)
open TypedArrayFactoryComposition (followed required)
open TypedCtorNewComposition (executeAt executeAt_iff expect expect_iff inherited inherited_iff)
open TypedArrayFamily (address)
open TypedArrayStates (targetId bufferId)
open TypedCtorNew (parent fresh)
open TypedCtorProto (calls)
open Objects.SpeciesConstructor (ctorKey)
variable {sep empty : Bool}

def place (src dst : Element) : Code Unit Unit :=
  (executeAt (Flow.Linear.emit fun h => h.allocate (fresh src)) (parent dst) targetId
    (body src dst)).bind fun _ =>
  require ((body src dst).node destination = none) <|
  (executeAt (Flow.Linear.emit fun h => h.allocate (fresh dst)) (body src dst) destination
    (complete src dst)).bind fun _ =>
    expect ((complete src dst).node targetId = some (fresh src))

theorem placed (src dst : Element) : Trace (place src dst) () () () := by
  have graph := visible src dst 0 false zeros
  rw [place,followed,executeAt_iff,required,followed,executeAt_iff,expect_iff]
  refine ⟨?_,graph.newId,?_,graph.donor⟩
  · rw [Trace,Flow.Linear.trace_iff,Flow.Linear.emit_effect]
    change some (((parent dst).allocate (fresh src)).1,body src dst) = _
    rw [donorPosition]
  · rw [Trace,Flow.Linear.trace_iff,Flow.Linear.emit_effect]
    change some (((body src dst).allocate (fresh dst)).1,complete src dst) = _
    rw [resultPosition]

def identity (src dst : Element) : Code Unit Unit :=
  let h := complete src dst
  require (TypedArrayIndex.route ctorKey = some .ordinary) <|
    (executeAt (TypedIntrinsic.read calls destination ctorKey 2) h
      (.normal (.object (address .constructor dst))) h).bind fun _ =>
    expect (Objects.Lineage.reflectGet h (.object destination) =
      some (.normal (.object (address .prototype dst)),h))

theorem identity_iff :
    Trace (identity e d) () () () ↔ Visible e d n le h := by
  constructor
  · exact fun _ => visible _ _ _ _ _
  · intro known
    have read := known.ctor calls
    rw [TypedArrayIndex.ordinary_fetch TypedSpecies.ordinary.1] at read
    rw [identity]
    dsimp only
    rw [required,followed,executeAt_iff,expect_iff,Trace,Flow.VM.execution_iff,
      TypedIntrinsic.read_iff,Objects.get_iff]
    exact ⟨rfl,read,known.proto ⟨0,fun _ => none,fun s _ _ => s⟩⟩

def length (e : Element) (n : Nat) :=
  inherited ⟨e,0,some n⟩ (n*e.bytes) .length (TypedArrayBrands.number n)

def backing (e : Element) (n : Nat) :=
  inherited ⟨e,0,some n⟩ (n*e.bytes) .buffer (.object bufferId)

theorem length_ok (e : Element) (n : Nat) : Trace (length e n) () () () :=
  (inherited_iff (measured e n).1).mpr (measured e n).1

theorem backing_ok (e : Element) (n : Nat) : Trace (backing e n) () () () :=
  (inherited_iff (measured e n).2).mpr (measured e n).2

def geometryChecks (w : Witness) (d : Element) (n : Nat) (first : Bool) : Code Unit Unit :=
  let different := expect ((target d n destination).id ≠ w.id)
  if first then different.bind fun _ => length d n else (length d n).bind fun _ => different

theorem geometry_iff {first : Bool} :
    Trace (geometryChecks w d n first) () () () ↔ (target d n destination).id ≠ w.id := by
  rw [geometryChecks]
  dsimp only
  cases first with
  | true =>
    rw [ite_eq_left rfl,followed,expect_iff]
    exact ⟨And.left,fun h => ⟨h,length_ok _ _⟩⟩
  | false =>
    rw [ite_eq_right Bool.false_ne_true,followed,expect_iff]
    exact ⟨And.right,fun h => ⟨length_ok _ _,h⟩⟩

def checkBuffer (w : Witness) (d : Element) (n : Nat) (sep : Bool) : Code Unit Unit :=
  if sep then
    (backing d n).bind fun _ =>
    (backing w.view.element n).bind fun _ =>
    expect ((target d n destination).view.buffer ≠ w.view.buffer)
  else .done ()

theorem checkBuffer_iff :
    Trace (checkBuffer w d n sep) () () () ↔
    (sep = true → w.view.buffer ≠ (target d n destination).view.buffer) := by
  cases sep with
  | false => exact ⟨fun _ no => (by cases no),fun _ => .refl⟩
  | true =>
    rw [checkBuffer,ite_eq_left rfl,followed,followed,expect_iff]
    exact ⟨fun h _ => Ne.symm h.2.2,fun ne => ⟨backing_ok _ _,backing_ok _ _,Ne.symm (ne rfl)⟩⟩

end JsProof.Test262.TypedCtorCopyComposition
