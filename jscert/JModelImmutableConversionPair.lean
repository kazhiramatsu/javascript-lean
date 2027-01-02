import JModelImmutableConversionRow
import JModelImmutableWindowGate
import FlowBufferMoveBytes

/-!
A pair of boundaries uses two real conversion programs. Both operate on
the evolving trace and leave the current receiver available to the slice
plan. Compare bytes against an independently filled reference buffer.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.ImmutableConversionPair
open Test262 Test262.BufferConversions Objects Objects.Buffers Objects.Buffers.Lock
open AsyncMachine (Ends)
open Flow.Linear (Code effect)
open ImmutableMachine (action ask query)
open ImmutableWindowGate (ConvertPlan Implements call)
open ImmutableConversionRow (resolved number)
open BufferMoveComposition (fill fill_eq)
variable {e d : Entry} {a z : Resolved} {bytes : DataViews.Bytes}

def argument (x : Arg) (side : Side) : ConvertPlan Trace :=
  (Flow.Linear.Cell.right.embed (number x side)).bind (fun result => .done (asBound result))

theorem argument_eq (x : Arg) (side : Side) :
    Implements (argument x side) (x.hook side) := by
  intro b s
  rw [argument,Flow.Linear.sequence,Flow.Linear.Cell.embedded,number,
    Flow.Linear.action,Arg.hook]
  dsimp only [Flow.Linear.Cell.right]
  cases x.number side s with
  | none => rfl
  | some result => obtain ⟨_,_⟩ := result; rfl

def Painted (h : DataViews.Bytes) :=
  Ends (fill 0 0 (BufferCopy.patternAt 0 8)) DataViews.zeros () h

theorem painted_iff : Painted bytes ↔ Filled bytes := by
  rw [Painted,AsyncMachine.relation,Flow.Linear.store_iff,fill_eq]
  rfl

structure Pair (e d : Entry) (a z : Resolved) : Prop where
  first : Ends (ImmutableConversionRow.resolve .slice e.row) () a ()
  last : Ends (ImmutableConversionRow.resolve .slice d.row) () z ()
  left : padded e = true ↔ ∃ t, a.padded = some t
  right : padded d = true ↔ ∃ t, z.padded = some t
  slice : ∀ x y f g, Uses a x f → Uses z y g →
    Ends (call (argument x .start) (argument y .stop)) (Lock.receiver 32 none,[])
      (.ok (portion e.row d.row)) (Lock.receiver 32 none,g.after .stop (f.after .start []))
  length : inspect (.byteLength false) (some (Window.target (portion e.row d.row)).slots) =
    .normal (sizeValue (expected e.row d.row))
  immutable : Lock.enter .getter (some (Window.target (portion e.row d.row))) = .observed true
  view : (Move.live 2 (expected e.row d.row) none).length = some (expected e.row d.row)
  schedule : (reference a z).script =
    (List.range (expected e.row d.row)).map (fun i => ArrayEdit.Action.copy 4 5
      (offset e.row.expected+i) i) ++ [.resize 5 (expected e.row d.row)]
  compare : ∀ h k, Painted h → Painted k → ∀ le i, i < expected e.row d.row →
    Move.peek 2 (Slice.copy 0 2 (offset e.row.expected) (expected e.row d.row) h) le i =
      Move.peek 0 k le ((reference a z).start+i)

theorem pair_iff : Pair e d a z ↔ GoodPair e d a z := by
  constructor
  · intro p
    exact ⟨resolved.mp p.first,resolved.mp p.last,p.left,p.right,
      fun x y f g used ok => Window.slice_iff.mpr
        ((ImmutableWindowGate.trace (argument_eq _ _) (argument_eq _ _)).mp
          (p.slice x y f g used ok)),p.length,p.immutable,p.view,p.schedule,
      fun h k w v => p.compare h k (painted_iff.mpr w) (painted_iff.mpr v)⟩
  · intro p
    exact ⟨resolved.mpr p.start,resolved.mpr p.stop,p.first,p.last,
      fun x y f g used ok =>
        (ImmutableWindowGate.trace (argument_eq _ _) (argument_eq _ _)).mpr
          (Window.slice_iff.mp (p.success x y f g used ok)),p.length,p.immutable,p.view,
      p.referencePlan,fun h k w v => p.bytesEqual h k (painted_iff.mp w) (painted_iff.mp v)⟩

end JsProof.JSCert.Registered.ImmutableConversionPair
