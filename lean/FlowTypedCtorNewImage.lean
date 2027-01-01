import FlowTypedCtorNewSource
import FlowTypedFillPrepare
import Test262TypedCtorNewObserve

/-! The ordinary object and integer-indexed store use the same fresh
identity. Construction itself makes no observation of its constructor
property. A shape assertion can read it through the prototype later. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedCtorNewComposition
open TypedCtorNew
open Objects.TypedArrays (Element)
open Objects.DataViews (Bytes)
open TypedArrayFamily (Factory Features)
open TypedArrayIndex (Snapshot)
open ByteConversions (Column atIndex)
open Values (Datum)
open Flow.Linear (Code machine expansion fetch require isolate isolate_iff)
open DataViewFlow (Trace)
open Flow (Runs)
open TypedArrayFactoryComposition (followed required)
variable {x : Source} {e src : Element} {le : Bool} {f : Factory}
  {cs : Column} {mem : Bytes} {post : Post} {a : Actual} {b : Buffer} {n : Nat}
open TypedArrayStates (targetId)
open TypedArrayFamily (address)
open Objects.SpeciesConstructor (ctorKey)

def attach (e : Element) (a : Snapshot) : Code Unit Unit :=
  require ((parent e).node a.record.id = none) <|
    executeAt (Flow.Linear.emit fun h => h.allocate (fresh e)) (parent e) a.record.id (view e)

theorem attach_iff {a : Snapshot} (id : a.record.id = targetId) :
    Trace (attach e a) () () () ↔ Projected e a := by
  rw [attach,required,executeAt_iff,Trace,Flow.Linear.trace_iff,Flow.Linear.emit_effect]
  constructor
  · exact fun _ => projected e a id
  · intro ok
    refine ⟨ok.1,?_⟩
    change some (((parent e).allocate (fresh e)).1,view e) = some (a.record.id,view e)
    rw [placed,id]

def inspect (e : Element) (a : Snapshot) : Code Unit Unit :=
  let id := a.record.id
  require (TypedArrayIndex.route ctorKey = some .ordinary) <|
    (executeAt (TypedIntrinsic.read TypedCtorProto.calls id ctorKey 2) (view e)
      (.normal (.object (address .constructor e))) (view e)).bind fun _ =>
    expect (Objects.Lineage.reflectGet (view e) (.object id) =
      some (.normal (.object (address .prototype e)),view e))

theorem inspect_iff {a : Snapshot} (id : a.record.id = targetId) :
    Trace (inspect e a) () () () ↔ Projected e a := by
  rw [inspect]
  dsimp only
  rw [required,followed,expect_iff,executeAt_iff,Trace,Flow.VM.execution_iff,
    TypedIntrinsic.read_iff,Objects.get_iff]
  constructor
  · exact fun _ => projected e a id
  · intro ok
    have fetched := ok.2.2.2 TypedCtorProto.calls
    rw [TypedArrayIndex.ordinary_fetch (TypedArrayIndex.classified_iff.mp rfl)] at fetched
    refine ⟨rfl,fetched,?_⟩
    rw [id]
    exact Objects.Lineage.direct_iff.mpr ⟨_,(nodes e).1,rfl⟩

def build (x : Source) (e : Element) (f : Factory) (le : Bool) : Code Unit Bytes :=
  (acquire e x).bind fun _ =>
  (TypedFill.prepare (x.sample e) e f le).bind fun image =>
  (attach e ((x.sample e).snapshot e f le image)).bind fun _ => .done image

theorem build_iff :
    Trace (build x e f le) () mem () ↔
    x.allocation e ∧ Trace (TypedFill.prepare (x.sample e) e f le) () mem () ∧
    Projected e ((x.sample e).snapshot e f le mem) := by
  rw [build,followed,acquire_iff]
  refine and_congr_right fun _ => ?_
  rw [Trace,Flow.VM.execution_iff,Runs.bind_iff]
  constructor
  · rintro ⟨image,⟨⟩,prepared,rest⟩
    obtain ⟨⟨⟩,⟨⟩,placed,done⟩ := Runs.bind_iff.mp rest
    cases done
    exact ⟨Flow.VM.execution_iff.mpr prepared,(attach_iff rfl).mp (Flow.VM.execution_iff.mpr placed)⟩
  · rintro ⟨prepared,placed⟩
    exact ⟨mem,(),Flow.VM.execution_iff.mp prepared,Runs.bind_iff.mpr
      ⟨(),(),Flow.VM.execution_iff.mp ((attach_iff rfl).mpr placed),.done⟩⟩

theorem built (run : Trace (build x e f le) () mem ()) : Made x e f le mem := by
  obtain ⟨acquired,physical,project⟩ := build_iff.mp run
  exact ⟨acquired,TypedFill.prepared physical,project⟩

theorem realize (ready : Made x e f le mem) :
    ∃ image, Trace (build x e f le) () image () ∧ TypedFill.Same image mem := by
  obtain ⟨image,prepared,same⟩ := TypedFill.realize ready.physical
  exact ⟨image,build_iff.mpr ⟨ready.setup,prepared,projected _ _ rfl⟩,same⟩

end JsProof.Test262.TypedCtorNewComposition
