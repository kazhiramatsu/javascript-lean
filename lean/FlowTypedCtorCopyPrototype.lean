import FlowTypedCtorCopyResult
import FlowClassOrdinarySet

/-! The source buffer's own constructor and @@species are installed
before the copy. The copy program does not consult them. A fresh
ArrayBuffer has the intrinsic prototype regardless of their values. -/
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
open TypedCtorNew (World)

def assign (i : Nat) (key : Objects.Key) (v : Objects.Value) : Code World Unit :=
  (Flow.OrdinaryAccess.set (TypedIntrinsic.dispatch calls) i key v (.object i) 2).bind fun out =>
    require (out = .normal true) (.done ())

theorem assign_iff {i : Nat} {key : Objects.Key} {v : Objects.Value} {h t : World} :
    Trace (assign i key v) h () t ↔
    Objects.set calls h i key v (.object i) 2 = some (.normal true,t) := by
  rw [assign,Trace,Flow.VM.execution_iff,Runs.bind_iff]
  constructor
  · rintro ⟨_,_,set,check⟩
    obtain ⟨rfl,done⟩ := Flow.Linear.require_iff.mp check
    cases done
    exact (Flow.OrdinaryAccess.set_iff (TypedIntrinsic.dispatches calls) _ _ _ _ _).mp set
  · intro ok
    exact ⟨.normal true,_,(Flow.OrdinaryAccess.set_iff (TypedIntrinsic.dispatches calls)
      _ _ _ _ _).mpr ok,Flow.Linear.require_iff.mpr ⟨rfl,.done⟩⟩

def install (empty : Bool) : Code World Unit :=
  (assign 0 ctorKey (.object 2)).bind fun _ =>
    assign 2 TypedSpecies.symbol (slot empty)

theorem install_iff : Trace (install empty) initial () (altered empty) ↔ Installed empty := by
  constructor
  · exact fun _ => installed _
  · intro ok
    obtain ⟨first,second,_⟩ := ok calls
    rw [Trace,Flow.VM.execution_iff,install,Runs.bind_iff]
    exact ⟨(),stored,Flow.VM.execution_iff.mp (assign_iff.mpr first),
      Flow.VM.execution_iff.mp (assign_iff.mpr second)⟩

def allocateBuffer : Code World Unit :=
  .read fun before =>
    (Flow.Linear.emit (fun h => h.allocate buffer)).bind fun id =>
    .read fun after =>
      require (id ≠ 0 ∧ before.node id = none ∧ after.node id = some buffer) <|
      require (Objects.Lineage.reflectGet after (.object id) = some (.normal (.object 1),after))
        (.done ())

theorem allocated (empty : Bool) :
    Trace allocateBuffer (altered empty) () ((altered empty).allocate buffer).2 := by
  let h := altered empty
  rw [allocateBuffer,Trace,Flow.VM.execution_iff,Runs.read_iff,Runs.bind_iff]
  exact ⟨(h.allocate buffer).1,(h.allocate buffer).2,Flow.Linear.runs_iff.mpr rfl,
    .read (Flow.Linear.require_iff.mpr ⟨⟨(by decide : (5:Nat) ≠ 0),
      h.allocate_fresh buffer,h.node_allocate buffer⟩,Flow.Linear.require_iff.mpr ⟨rfl,.done⟩⟩)⟩

def prototype (w : Witness) (d : Element) (n : Nat) (le : Bool) (s : Bytes) (empty : Bool) :
    Code Unit Unit :=
  (backing w.view.element n).bind fun _ =>
  (executeAt (install empty) initial () (altered empty)).bind fun _ =>
  (deliver w d n le s).bind fun _ =>
  (backing d n).bind fun _ =>
    executeAt allocateBuffer (altered empty) () ((altered empty).allocate buffer).2

theorem prototype_iff (same : Same s zeros) :
    Trace (prototype w d n le s empty) () () () ↔
      TypedCtorCopy.Result w d n le ∧ DefaultBuffer empty w d := by
  rw [prototype,followed,followed,executeAt_iff,install_iff,followed,deliver_iff same,
    followed,executeAt_iff]
  constructor
  · rintro ⟨_,installed,ready,_,_⟩
    have bufferOK := defaultBuffer empty ready.initialized
    exact ⟨ready,installed,bufferOK.2⟩
  · rintro ⟨ready,installed,_⟩
    exact ⟨backing_ok _ _,installed,ready,backing_ok _ _,allocated empty⟩

def reject (w : Witness) (e : Element) (n : Nat) (le : Bool) (s : Bytes) : Code Unit Unit :=
  (isolate s (transfer w e le)).bind fun out =>
    require (out.1 = .typeError) <| expect (plan w e = .mismatch (n*e.bytes))

theorem reject_iff :
    Trace (reject w e n le s) () () () ↔
      plan w e = Route.mismatch (n*e.bytes) ∧ Route.reply e destination (plan w e) = .typeError := by
  rw [reject,Trace,Flow.VM.execution_iff,Runs.bind_iff]
  constructor
  · rintro ⟨_,⟨⟩,_,next⟩
    have route := expect_iff.mp (Flow.VM.execution_iff.mpr (Flow.Linear.require_iff.mp next).2)
    exact ⟨route,by rw [route]; rfl⟩
  · rintro ⟨route,_⟩
    exact ⟨(.typeError,s),(),isolate_iff.mpr ⟨Flow.VM.execution_iff.mp (mismatch route),rfl⟩,
      Flow.Linear.require_iff.mpr ⟨rfl,Flow.VM.execution_iff.mp (expect_iff.mpr route)⟩⟩

end JsProof.Test262.TypedCtorCopyComposition
