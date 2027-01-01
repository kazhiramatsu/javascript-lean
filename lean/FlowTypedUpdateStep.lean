import FlowTypedUpdateInvoke
import FlowTypedIndexQuery
import FlowLinearComponent
import Test262TypedArrayUpdateObserve

/-! The captured descriptor is copied from the current bytes. Updating the target projects only the mutable state while the
separate descriptor binding survives until a later capture. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.TypedArrayUpdateComposition
open TypedArrayUpdate
open Objects (Descriptor Key Object Heap)
open TypedArrayWrite (Layout fromView fromHeap)
open Flow.Linear (Code machine effect expansion fetch require)
open TypedArrayFamily (Factory Features visits_iff Visits)
open Objects.TypedArrays (Element)
variable {S : Type} {c : Layout} {s t : TypedArrayWrite.State S} {saved next : Option Descriptor}

abbrev Frame (S : Type) := TypedArrayWrite.State S × Option Descriptor

def view : Flow.Linear.Projection (TypedArrayWrite.State S) (Frame S) :=
  Flow.Linear.projection Prod.fst (fun r state => (state,r.2))
    (fun _ _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl)

def command (c : Layout) : TypedArrayUpdate.Op → Code (Frame S) Unit
  | .query q => .read fun r =>
    Flow.Linear.ask (TypedArrayIndexComposition.query (c.snapshot r.1) q) fun _ => .done ()
  | .capture key => .read fun r =>
    Flow.Linear.ask (TypedArrayIndexComposition.own (c.snapshot r.1) r.1.heap key) fun slot =>
      fetch slot fun d => .write (r.1,some d) (.done ())
  | .field access expect => .read fun r =>
    fetch r.2 fun d =>
      require (TypedArrayIndex.observed access (some d) = some (.primitive expect)) (.done ())
  | .edit key event expect => .read fun r =>
    (view.lift id (attempt c key r.2 event)).bind fun actual =>
      require (actual = expect) (.done ())

theorem command_iff {op : TypedArrayUpdate.Op} :
    Flow.Runs machine (command c op) (s,saved) () (t,next) ↔
    Transition c s saved op t next := by
  cases op with
  | query q =>
    rw [command,Flow.Runs.read_iff,Flow.Linear.ask_iff]
    constructor
    · rintro ⟨⟨⟩,ran,last⟩
      cases last
      exact .read (TypedArrayIndexComposition.query_iff.mp (Flow.Linear.Query.trace.mp ran))
    · intro move
      cases move with
      | read answer =>
        exact ⟨(),Flow.Linear.Query.trace.mpr (TypedArrayIndexComposition.query_iff.mpr answer),.done⟩
  | capture key =>
    rw [command,Flow.Runs.read_iff,Flow.Linear.ask_iff]
    constructor
    · rintro ⟨slot,ran,last⟩
      cases slot with
      | none => cases last
      | some d =>
        cases Flow.Runs.write_iff.mp last
        exact .capture (TypedArrayIndexComposition.own_iff.mp (Flow.Linear.Query.trace.mp ran))
    · intro move
      cases move with
      | capture atKey =>
        exact ⟨_,Flow.Linear.Query.trace.mpr (TypedArrayIndexComposition.own_iff.mpr atKey),
          .write .done⟩
  | field access expect =>
    rw [command,Flow.Runs.read_iff]
    constructor
    · intro run
      cases saved with
      | none => cases run
      | some d =>
        obtain ⟨ok,last⟩ := Flow.Linear.require_iff.mp run
        cases last
        exact .field rfl ok
    · intro move
      cases move with
      | field hit ok => cases hit; exact Flow.Linear.require_iff.mpr ⟨ok,.done⟩
  | edit key event expect =>
    rw [command,Flow.Runs.read_iff,Flow.Runs.bind_iff]
    constructor
    · rintro ⟨answer,mid,ran,last⟩
      obtain ⟨rfl,done⟩ := Flow.Linear.require_iff.mp last
      cases done
      obtain ⟨moved,same⟩ := (Flow.Linear.lift_iff view).mp ran
      change (t,saved) = (t,next) at same
      cases same
      exact .edit (invoked_iff.mp moved)
    · intro move
      cases move with
      | edit ran =>
        exact ⟨expect,(t,saved),(Flow.Linear.lift_iff view).mpr ⟨invoked_iff.mpr ran,rfl⟩,
          Flow.Linear.require_iff.mpr ⟨rfl,.done⟩⟩

end JsProof.Test262.TypedArrayUpdateComposition
