import FlowTlaKeyRun

/-! A single mixed-machine trace installs the execution capability,
runs class construction and all observer calls, then delivers the
module completion. Both clock boundaries are returned as data. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.TlaKeyComposition
open ModuleAwaitKeys (number event result Awaited Suspensions)
open ModuleAwait (Clock)
open Flow (Runs)
open Values
open Classes
open Classes.WithComputed (State Stage Item Subject Assertion Receiver Access)
open Classes.ComputedFlow (Queue world)
open ModuleAwaitKeys (named Accessed Driver)
open Flow.Linear.Pair (left right left_then right_then left_iff right_iff)

def computation (p : WithComputed.Program) : Action Bool :=
  (right (ComputedFlow.create p.subject)).bind (naming p.subject p.statements p.items)

abbrev Boundary := Clock × Clock × Bool

def finish (first : Clock) (verdict : Bool) : Action Boundary :=
  .read fun w => (left (TlaComposition.complete result)).bind fun _ =>
    .done (first,w.1,verdict)

def program (p : WithComputed.Program) : Action Boundary :=
  (left TlaComposition.beginModule).bind fun _ => .read fun w =>
    (computation p).bind (finish w.1)

variable {s t : State} {c d last : Clock} {b : Bool} {p : WithComputed.Program}

theorem computation_iff :
    Runs machine (computation p) (c,ComputedFlow.initial p.global) b (d,t) ↔
    ∃ first, WithComputed.start p.global p.subject = some first ∧
      Driver p.subject p.statements c (.naming first p.items) d t b := by
  rw [computation,right_then]
  constructor
  · rintro ⟨q,u,start,body⟩
    exact ⟨_,ComputedFlow.create_iff.mp start,naming_iff.mp body⟩
  · rintro ⟨stage,start,body⟩
    exact ⟨Queue.ofStage stage,world stage,ComputedFlow.create_iff.mpr start,naming_iff.mpr body⟩

theorem finish_iff {entry : Clock} {verdict : Bool} {u : Clock} :
    Runs machine (finish entry verdict) (u,s) (c,d,b) (last,t) ↔
    TlaComposition.Delivery u result last ∧ entry = c ∧ u = d ∧ verdict = b ∧ s = t := by
  rw [finish,Runs.read_iff,left_then]
  constructor
  · rintro ⟨r,z,delivered,done⟩
    rw [TlaComposition.complete_eq] at delivered
    obtain ⟨eq,ends⟩ := Runs.done_iff.mp done
    cases ends
    cases eq
    cases (ModuleAwait.completed delivered).1
    exact ⟨TlaComposition.delivery_iff.mpr delivered,rfl,rfl,rfl,rfl⟩
  · rintro ⟨ok,rfl,rfl,rfl,rfl⟩
    exact ⟨_,_,Flow.Linear.trace_iff.mp ok,.done⟩

def Run (p : WithComputed.Program) (c d last : Clock) (b : Bool) (t : State) : Prop :=
  Flow.VM.Trace expansion
    (Flow.VM.start (program p) ({},ComputedFlow.initial p.global))
    (Flow.VM.start (.done (c,d,b)) (last,t))

theorem run_iff :
    Run p c d last b t ↔ ModuleAwait.beginModule = some c ∧
      Runs machine (computation p) (c,ComputedFlow.initial p.global) b (d,t) ∧
      TlaComposition.Delivery d result last := by
  rw [Run,Flow.VM.execution_iff,program,left_then]
  constructor
  · rintro ⟨⟨⟩,entry,boot,h⟩
    rw [Runs.read_iff,Runs.bind_iff] at h
    obtain ⟨v,⟨after,u⟩,body,endRun⟩ := h
    obtain ⟨delivery,eq,rfl,rfl,rfl⟩ := finish_iff.mp endRun
    change entry = c at eq
    subst entry
    exact ⟨TlaComposition.begin_eq.symm.trans
      (Flow.Linear.store_iff.mp (Flow.Linear.runs_iff.mpr boot)),body,delivery⟩
  · rintro ⟨boot,body,delivery⟩
    have hit := Flow.Linear.store_iff.mpr (TlaComposition.begin_eq.trans boot)
    exact ⟨(),c,Flow.Linear.runs_iff.mp hit,
      .read (Runs.bind_iff.mpr ⟨b,(d,t),body,finish_iff.mpr ⟨delivery,rfl,rfl,rfl,rfl⟩⟩)⟩

theorem Run.unique {e f a : Clock} {v : Bool} {u : State} (x : Run p c d last b t)
    (y : Run p e f a v u) : c = e ∧ d = f ∧ b = v ∧ last = a ∧ t = u := by
  obtain ⟨answer,same⟩ := (Flow.VM.execution_iff.mp x).deterministic (Flow.VM.execution_iff.mp y)
  cases answer
  cases same
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

end JsProof.Test262.TlaKeyComposition
