import FlowAsyncPromiseCapabilityDerived
import Test262AsyncPromiseCapabilityLaunch

/-!
The launch term has the same source-selected branches, listener and
body as the certificate. State inspected for a counter is the state
after all synchronous calls of the selected combinator.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncPromiseCapabilityComposition
open AsyncPromiseCapability hiding Flow
open PromiseMethod (Pair World Job)
open Flow.Linear (Code effect store fetch insist expansion)
open Flow.Linear.Builder (Fragment)
open Async (Outcome)


def counters (f : File) : Compiled f.readCounters := by
  unfold File.readCounters
  refine bind inspect fun s => ?_
  cases f with
  | exhausted =>
    refine bind (assign "nextCount" (PromiseMethod.number s.counts.next)) fun _ => ?_
    refine bind (assign "returnCount" (PromiseMethod.number s.counts.returns)) fun _ => ?_
    exact assign "callCount" (PromiseMethod.number s.counts.calls)
  | aborted => exact assign "callCount" (PromiseMethod.number s.counts.calls)
  | _ => exact ret ()

def link (id : Nat) (l : PromiseMethod.Link) : Compiled (connect id l) := by
  unfold connect
  refine bind inspect fun s => ?_
  refine bind (localStep (fun w => PromiseMethod.connect w id l)
    PromiseMethod.Segment.connect (PromiseMethodComposition.connect id l)
    (fun w => PromiseNative.changed (PromiseMethodComposition.connect_exact w id l))) fun _ => ?_
  exact ret s.world.fresh

def attach (f : File) (input : Pair) : Compiled (observe f input) := by
  unfold observe
  refine bind (counters f) fun _ => ?_
  cases f.listener with
  | none => exact halt
  | some l =>
    refine bind (link input.dest l) fun child => ?_
    dsimp only
    cases f.chained
    · refine bind (ret child) fun last => ?_
      refine bind (note (.observe input.dest (.promise last.dest))) fun _ => ?_
      exact ret _
    · refine bind (link child.dest (.thenPair .done .done)) fun last => ?_
      refine bind (note (.observe input.dest (.promise last.dest))) fun _ => ?_
      exact ret _

def withSentinel (settled poison : Bool) : Compiled (empty settled poison) := by
  unfold empty
  refine bind (make true) fun e => ?_
  refine bind (assign "thrown" e) fun _ => ?_
  exact combine _ _ _ _

def failing (n : Nat) : Compiled (aborted n) := by
  unfold aborted
  refine bind (make true) fun e => ?_
  refine bind (assign "thrown" e) fun _ => ?_
  exact combine .any (.custom (.saved e) false) false (.singleton n)

def program (f : File) : Compiled f.program := by
  unfold File.program
  cases f with
  | derived => exact subclass
  | empty settled poison => refine bind (withSentinel settled poison) fun i => ?_; exact attach _ i
  | exhausted b => refine bind (combine .any (.custom .fresh b) false .custom) fun i => ?_; exact attach _ i
  | aborted n => refine bind (failing n) fun i => ?_; exact attach _ i
  | custom => refine bind custom fun i => ?_; exact attach _ i
  | self race => refine bind (selfCall race) fun i => ?_; exact attach _ i

theorem launch_iff {f : File} {ready : Ready} :
    Flow.VM.Trace expansion (Flow.VM.start (program f).code {})
      (Flow.VM.start (.done ready.target) ready.state) ↔ f.launch = some ready := by
  rw [Fragment.trace,File.launch]
  change f.program.erase {} = _ ↔ _
  cases f.program.erase {} with
  | none => constructor <;> intro h <;> cases h
  | some p =>
    obtain ⟨a,s⟩ := p
    cases ready
    constructor <;> intro h <;> cases h <;> rfl

end JsProof.Test262.AsyncPromiseCapabilityComposition
