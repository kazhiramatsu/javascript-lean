import FlowTypedImmutableCreateCall
import FlowTypedImmutableTransfer

/-! In the from script, clearing the log preserves the residual
heap. The exhausted iterator stops before the spare result and the
mapper. In the of script, iterator data is universally quantified. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ImmutableCreateFlow
open TypedImmutableCreate (IteratorData State Memory Event operations start destination
  point one pair exhausted via ofItems clear)
open Objects.TypedArrays (Element)
open Objects.TypedArrays.Static (Context Frame)
open Objects.TypedArrays.Immutable.Machine (Pending)
open Flow.Linear (Code effect machine fetch)
open Flow (Runs)
open DataViewFlow (Trace)
open Values (Datum)
open ByteConversions (Column)
open TypedImmutableGate (full)
variable {ctx : Context} {h t : Memory} {d : IteratorData} {e : Element} {out : Pending State}
  {events : Column} {q : Frame} {p : TypedImmutableCreate.Program}
open Objects.TypedArrays.Immutable (World)
open TypedImmutableCreate (CallsChecked)
open Flow.TypedLocks (move move_iff)
open Flow.Linear (isolate isolate_iff)

def CheckedCalls (e : Element) : TypedImmutableCreate.Program → Prop
  | .ofItems xs => ∀ d, Failure e d ofItems (point {}) pair xs
  | .from d xs ys =>
    Failure e d (via 6) (point {}) one xs ∧
    Failure e d (via 7) (clear one.heap) (exhausted d) ys ∧
    (exhausted d).heap.extra.pending = [(18,d.spare)]

theorem checked_iff : CheckedCalls e p ↔ CallsChecked e p := by
  cases p with
  | ofItems => exact ⟨fun h d => failure_iff.mp (h d),fun h d => failure_iff.mpr (h d)⟩
  | «from» =>
    exact ⟨fun ⟨x,y,z⟩ => ⟨failure_iff.mp x,failure_iff.mp y,z⟩,
      fun ⟨x,y,z⟩ => ⟨failure_iff.mpr x,failure_iff.mpr y,z⟩⟩

def calls (w : World) (e : Element) (seed : IteratorData) :
    TypedImmutableCreate.Program → Code Memory Unit
  | .ofItems xs => invokeAt w e seed ofItems 3 xs
  | .from d xs ys =>
    (invokeAt w e d (via 6) 5 xs).bind fun _ => .read fun h =>
      .write (clear h) (invokeAt w e d (via 7) 8 ys)

def last : TypedImmutableCreate.Program → Memory
  | .ofItems _ => pair.heap
  | .from d _ _ => (exhausted d).heap

theorem completed (ok : CheckedCalls e p) (seed : IteratorData) :
    Trace (calls (destination e) e seed p) (point {}) () (last p) := by
  rw [Trace,Flow.VM.execution_iff]
  cases p with
  | ofItems => exact item_call (ok seed)
  | «from» =>
    exact Runs.bind_iff.mpr
      ⟨_,_,length_call ok.1,.read (.write (exhausted_call ok.2.1))⟩

def Trial (p : TypedImmutableCreate.Program) (e : Element) :=
  Trace (move (full e 2 0) (full e 2 1) 2) (start e) () (destination e) ∧ CheckedCalls e p

theorem trial_iff : Trial p e ↔ TypedImmutableCreate.Ran p e :=
  and_congr move_iff checked_iff

def execute (p : TypedImmutableCreate.Program) (seed : IteratorData) (e : Element) : Code Unit Unit :=
  (isolate (start e) (move (full e 2 0) (full e 2 1) 2)).bind fun created =>
    (isolate (point {}) (calls created.2 e seed p)).bind fun _ => .done ()

theorem executed (seed : IteratorData) (ok : Trial p e) : Trace (execute p seed e) () () () :=
  Flow.VM.execution_iff.mpr <| Runs.bind_iff.mpr
    ⟨_,_,isolate_iff.mpr ⟨Flow.VM.execution_iff.mp ok.1,rfl⟩,Runs.bind_iff.mpr
    ⟨_,_,isolate_iff.mpr ⟨Flow.VM.execution_iff.mp (completed ok.2 seed),rfl⟩,.done⟩⟩

end JsProof.Test262.ImmutableCreateFlow
