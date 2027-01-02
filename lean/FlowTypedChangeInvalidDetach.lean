import FlowTypedChangeInvalidLoop
import FlowTypedChangeLookup
import FlowTypedArrayFactoryDetach
import FlowTypedTransferDirect

/-! A detached receiver still has typed-array slots. Dispatch at the
store reconstructed from the post-detachment capacity, distinguishing
the bounds failure from the borrowed-method slot failure. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedChangeInvalidComposition
open TypedChangeInvalid
open TypedArrayFamily (Family Factory Features)
open Objects (Object Key Calls Heap)
open Objects.TypedArrays (Element)
open GeneratorMeta (V)
open Flow.Linear (Code machine require require_iff isolate isolate_iff)
open DataViewFlow (Trace)
open TypedArrayBrandComposition (send send_iff)
open TypedSetStoreComposition (assertResult assert_iff)
variable {e : Element} {f : Factory} {p : TypedChangeInvalid.Program} {m : Method}
  {o u : Object} {k : Key} {rows : Table} {v : V} {d : Bool}
open TypedArrayStates (Layout target)
open TypedArrayFactoryComposition (build build_iff actual detachView release followed)
open TypedTransferPlans (Direct direct_iff)
open TypedChangeComposition (Inherited inherited_iff)
open Objects.TypedArrays (Capacity)
variable {l : Layout} {n : Nat}

def sendAfter (m : Method) (l : Layout) : Code Capacity Unit :=
  .read fun cap =>
    (isolate (l.store cap) (send .direct (.object m.entry.id) target m.args)).bind fun result =>
      require (result.1 = .fail .bounds) (.done ())

theorem after_iff :
    Trace (sendAfter m l) .detached () .detached ↔
    TypedArrayBrands.call (l.store .detached) (.object m.entry.id) target m.args =
      some (.fail .bounds) := by
  rw [Trace,Flow.VM.execution_iff,sendAfter,Flow.Runs.read_iff,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨⟨x,t⟩,_,done,more⟩
    have ok : x = .fail .bounds := (require_iff.mp more).1
    subst x
    exact (send_iff.mp (Flow.VM.execution_iff.mpr (isolate_iff.mp done).1)).1
  · intro bad
    exact ⟨(.fail .bounds,l.store .detached),.detached,
      isolate_iff.mpr ⟨Flow.VM.execution_iff.mp (send_iff.mpr ⟨bad,rfl⟩),rfl⟩,
      require_iff.mpr ⟨rfl,.done⟩⟩

def cutoff (m : Method) (l : Layout) :=
  (detachView l).bind fun _ => sendAfter m l

def Detached (m : Method) (l : Layout) (n : Nat) :=
  Trace (cutoff m l) (.live n) () .detached ∧ Inherited m.name m.entry.id l ∧
    Objects.TypedArrays.read (l.store .detached).slots target =
      some (TypedArrayStates.targetId,l.view)

theorem detached_iff :
    Detached m l n ↔ TypedArraySetup.Detached l n ∧ Fails m l := by
  rw [Detached,inherited_iff]
  constructor
  · rintro ⟨run,lookup,found⟩
    obtain ⟨⟨⟩,cap,first,last⟩ := Flow.Runs.bind_iff.mp (Flow.VM.execution_iff.mp run)
    obtain ⟨gone,rfl⟩ := release.mp (Flow.VM.execution_iff.mpr first)
    exact ⟨gone,lookup,found,after_iff.mp (Flow.VM.execution_iff.mpr last)⟩
  · rintro ⟨gone,lookup,found,call⟩
    exact ⟨Flow.VM.execution_iff.mpr (Flow.Runs.bind_iff.mpr
      ⟨(),.detached,Flow.VM.execution_iff.mp (release.mpr ⟨gone,rfl⟩),
        Flow.VM.execution_iff.mp (after_iff.mpr call)⟩),lookup,found⟩

def create (p : TypedChangeInvalid.Program) (f : Factory) (e : Element) :=
  assertResult (build p.request e f) (actual p.request e f)

def Observe (p : TypedChangeInvalid.Program) (f : Factory) (e : Element) :=
  Detached p.op (p.request.layout e f) (p.request.capacity e)

theorem observe_iff : (Trace (create p f e) () () () ∧ Observe p f e) ↔
    TypedChangeInvalid.Checked p f e := by
  rw [create,assert_iff,build_iff,and_iff_left rfl,Observe,detached_iff]
  exact ⟨fun ⟨a,b,c⟩ => ⟨a,b,c⟩,fun ok => ⟨ok.instantiated,ok.detachedBuffer,ok.stopped⟩⟩

def Extra (p : TypedChangeInvalid.Program) :=
  ∀ flags half, Direct (create p) (Observe p) (Family.numeric.elements half)
    (TypedArraySetup.factories .buffers flags)

theorem extra_iff : Extra p ↔ DetachLoop p := by
  constructor
  · intro all flags f hit half
    exact (direct_iff (fun _ _ => observe_iff)).mp (all flags half) f hit
  · intro old flags half
    exact (direct_iff (ok:=TypedChangeInvalid.Checked p) (fun _ _ => observe_iff)).mpr
      (fun f hit => old flags f hit half)

end JsProof.Test262.TypedChangeInvalidComposition
