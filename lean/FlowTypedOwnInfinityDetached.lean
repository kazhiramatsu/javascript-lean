import FlowTypedOwnInfinityScope
import FlowTypedArrayFactoryDetach
import FlowTypedStorageGetter

/-! Keep the identities in the constructor, getter and lexical
projections distinct. The same element and capacity determine both
the getter result and the point at which the host severs the buffer. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedOwnInfinityComposition
open TypedOwnInfinity
open Objects (Heap)
open Objects.TypedArrays (Element)
open Objects.DataViews (Bytes zeros)
open TypedInputCells (State)
open GeneratorMeta (V key num)
open Flow.Linear (Code)
open DataViewFlow (Trace)
open TypedCtorNewComposition (expect expect_iff executeAt executeAt_iff)
open TypedArrayFactoryComposition (followed)
variable {p : TypedOwnInfinity.Program} {e : Element} {v : Nat}
open TypedArrayStates (Layout bufferId)
open TypedArrayFactoryComposition (detachView release)
open TypedArrayInstances (Getter)

def afterRelease (e : Element) (v : Nat) (le : Bool) (data : Bytes) : Code Unit Unit :=
  (probe e le data v "Infinity" (.primitive (.number .posInfinity))).bind fun _ =>
    (probe e le data v "assert" (.object 3)).bind fun _ =>
      probe e le data v "counter" (num v)

def detach (e : Element) : Code Unit Unit :=
  executeAt (detachView ⟨e,0,some 1⟩) (.live (1*e.bytes)) () .detached

def Moved (e : Element) (v : Nat) : Prop :=
  location.target ≠ location.block ∧
  (location.view e).view = ⟨e,location.block,0,some 1⟩ ∧
  (location.view e).capacity = .live (1*e.bytes) ∧
  TypedStorage.Returned ⟨e,0,some 1⟩ (.live (1*e.bytes)) .buffer (.object bufferId) ∧
  Trace (detach e) () () () ∧ (failed e).capacity = .detached ∧
  Miss v "Infinity" ∧ Miss v "assert" ∧ Miss v "counter" ∧
  ∀ le data, Trace (afterRelease e v le data) () () ()

theorem moved_iff : Moved e v ↔ DetachedScope e v := by
  rw [Moved,TypedStorage.returned_iff,detach,executeAt_iff,release,and_iff_left rfl]
  constructor
  · rintro ⟨a,b,c,d,f,g,first,second,third,seen⟩
    have rows := fun le data => followed.mp (seen le data)
    exact ⟨a,b,c,d,f,g,
      outer_iff.mp ⟨first,fun le data => (rows le data).1⟩,
      outer_iff.mp ⟨second,fun le data => (followed.mp (rows le data).2).1⟩,
      outer_iff.mp ⟨third,fun le data => (followed.mp (rows le data).2).2⟩⟩
  · intro s
    obtain ⟨m₁,a⟩ := outer_iff.mpr s.outside
    obtain ⟨m₂,b⟩ := outer_iff.mpr s.harness
    obtain ⟨m₃,c⟩ := outer_iff.mpr s.query
    exact ⟨s.distinct,s.layout,s.before,s.buffer,s.detach,s.after,m₁,m₂,m₃,fun le data =>
      followed.mpr ⟨a le data,followed.mpr ⟨b le data,c le data⟩⟩⟩

end JsProof.Test262.TypedOwnInfinityComposition
