import FlowTypedImmutableDenied

/-! Connect the canonical byte writer to the actual transferred view.
A different representation of pointwise-equal source bytes cannot
change the protection bit, capacities or validation order. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ImmutableTrial
open Objects.TypedArrays.Immutable (Access World Protection Method)
open Objects.TypedArrays (Element Witness)
open Objects.DataViews (Bytes zeros)
open Flow.Linear (Code machine)
open DataViewFlow (Trace)
open Values (Datum Number)
open ByteConversions (Column)
open TypedArrayFamily (Family Factory Features)
variable {e : Element} {le : Bool} {m : Method} {w : World} {n i : Nat}
  {s t : Bytes} {xs ys : Column} {x : Datum}
open TypedImmutableGate (full slots initial Denied)
open Flow.TypedLocks (enter inspect move move_iff)
open Flow.Linear (isolate isolate_iff require require_iff)
open Objects.TypedArrays.Immutable (transfer transferred Fresh)
open TypedFill (fill)
open Flow (Runs)

theorem canonical_denial (denied : Rejection m e le xs) :
    ∃ mem t, Trace (fill (full e xs.length 0) le 0 xs) zeros () mem ∧
      Trace (move (full e xs.length 0) (full e xs.length 1) xs.length)
        (initial e xs.length mem) () t ∧ Denial m e xs.length t := by
  obtain ⟨w,⟨⟨s,⟨⟨mem,wrote,_⟩,_⟩,moved⟩,_⟩,blocked⟩ := denied
  have prior := move_iff.mp moved
  have start := prior.start
  have equal := prior.ran
  cases equal
  have ready : Fresh (initial e xs.length mem) (full e xs.length 0) (full e xs.length 1)
      xs.length := ⟨start.live,start.usable,start.apart,start.same,start.original,start.full,
      start.first,start.next,start.sourceCapacity,start.targetCapacity,start.fixed⟩
  have ok := denied_iff.mp blocked
  exact ⟨mem,_,wrote,move_iff.mpr (transferred ready),
    denied_iff.mpr ⟨ok.reason,ok.aborted,ok.readable⟩⟩

def attempt (m : Method) (e : Element) (n : Nat) : Code World Unit :=
  (move (full e n 0) (full e n 1) n).bind fun _ =>
    (enter (realm e n) m (.object 3)).bind fun result =>
      require (result = .denied .immutable) <|
        (inspect (realm e n) .read (.object 3)).bind fun value =>
          require (value = .valid (full e n 1)) (.done ())

def probe (m : Method) (e : Element) (le : Bool) (xs : Column) : Code Unit Unit :=
  (isolate zeros (fill (full e xs.length 0) le 0 xs)).bind fun src =>
    (isolate (initial e xs.length src.2) (attempt m e xs.length)).bind fun _ => .done ()

theorem probe_run (denied : Rejection m e le xs) : Trace (probe m e le xs) () () () := by
  obtain ⟨mem,t,writes,moved,blocked,readable⟩ := canonical_denial denied
  have run : Runs machine (attempt m e xs.length) (initial e xs.length mem) () t :=
    Runs.bind_iff.mpr ⟨(),t,Flow.VM.execution_iff.mp moved,Runs.bind_iff.mpr
      ⟨_,_,Flow.VM.execution_iff.mp blocked,require_iff.mpr ⟨rfl,Runs.bind_iff.mpr
        ⟨_,_,Flow.VM.execution_iff.mp readable,require_iff.mpr ⟨rfl,.done⟩⟩⟩⟩⟩
  exact Flow.VM.execution_iff.mpr (Runs.bind_iff.mpr
    ⟨_,(),isolate_iff.mpr ⟨Flow.VM.execution_iff.mp writes,rfl⟩,Runs.bind_iff.mpr
      ⟨_,(),isolate_iff.mpr ⟨run,rfl⟩,.done⟩⟩)

end JsProof.Test262.ImmutableTrial
