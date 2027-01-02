import JModelPipeline
import FlowCallbackBoundary

/-!
A completed callback traversal is observable in any prior event log.
The bounded machine retains the full heap and completion on a successful
return, including an abrupt return. Exhaustion blocks the traversal. A
continuation receives the new events in reverse order ahead of the prior
log, which it may use to distinguish holes, seeds and actual calls.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.CallbackSegment
open Flow Objects.ArrayCallback
open Flow.Callback
variable {S A : Type} {ops : Ops S} {h : Objects.Heap S} {r : Objects.ArrayCallback.Request}
  {out other : Trail S} {cap : Nat} {log : List Event}

def after (out : Trail S) (log : List Event) : Profile.State S :=
  ⟨out.heap,out.events.reverse ++ log⟩

def Whole (ops : Ops S) (h : Objects.Heap S) (r : Objects.ArrayCallback.Request) (out : Trail S) :=
  ∀ log, VM.Trace (Profile.machine ops).expand
    (VM.start (Profile.execute ops r) ⟨h,log⟩)
    (VM.start (.done (Observation.exit id out.result)) (after out log))

def Bounded (ops : Ops S) (h : Objects.Heap S) (r : Objects.ArrayCallback.Request) (cap : Nat) (out : Trail S) :=
  ∀ log, VM.Trace (Profile.machine ops).expand
    (VM.start (Profile.bounded ops r cap) ⟨h,log⟩)
    (VM.start (.done out.result) (after out log))

theorem whole_iff : Whole ops h r out ↔ Executes ops h r out := by
  constructor
  · intro run
    have empty := VM.execution_iff.mp (run [])
    rw [after,List.append_nil] at empty
    exact Profile.executes_iff.mp empty
  · intro run log
    exact VM.execution_iff.mpr (Profile.runs_iff.mpr ⟨out,run,rfl⟩)

theorem after_exact {a b : Trail S} (same : a.result = b.result)
    (logEq : after a [] = after b []) : a = b := by
  have heap : a.heap = b.heap := congrArg Profile.State.heap logEq
  have rev : a.events.reverse ++ [] = b.events.reverse ++ [] :=
    congrArg Profile.State.log logEq
  have events := congrArg List.reverse rev
  rw [List.append_nil,List.append_nil,List.reverse_reverse,List.reverse_reverse] at events
  cases a; cases b; exact Trail.mk.injEq .. |>.mpr ⟨same,heap,events⟩

theorem run_iff : Bounded ops h r cap out ↔ Objects.ArrayCallback.run ops h r cap = some out := by
  constructor
  · intro ok
    obtain ⟨tr,hit,same,world⟩ := Profile.bounded_iff.mp (VM.execution_iff.mp (ok []))
    exact hit.trans (congrArg some (after_exact same world.symm))
  · intro hit log
    exact VM.execution_iff.mpr (Profile.bounded_iff.mpr ⟨out,hit,rfl,rfl⟩)

theorem bounded_iff : Bounded ops h r cap out ↔ Executes ops h r out ∧ out.events.length ≤ cap :=
  run_iff.trans Objects.ArrayCallback.run_iff

theorem Bounded.whole (p : Bounded ops h r cap out) : Whole ops h r out :=
  whole_iff.mpr (bounded_iff.mp p).1

theorem Whole.unique (left : Whole ops h r out) (right : Whole ops h r other) : out = other :=
  (whole_iff.mp left).deterministic (whole_iff.mp right)

theorem Whole.required (p : Whole ops h r out) :
    (∃ actual, Bounded ops h r cap actual) ↔ out.events.length ≤ cap := by
  constructor
  · rintro ⟨a,hit⟩
    cases p.unique hit.whole
    exact (bounded_iff.mp hit).2
  · exact fun ok => ⟨out,bounded_iff.mpr ⟨whole_iff.mp p,ok⟩⟩

theorem continue_iff {next : Objects.Completion Objects.Value → Profile.Code S A}
    {a : A} {t : Profile.State S} :
    VM.Trace (Profile.machine ops).expand
      (VM.start ((Profile.bounded ops r cap).bind next) ⟨h,log⟩)
      (VM.start (.done a) t) ↔
    ∃ out, Bounded ops h r cap out ∧ VM.Trace (Profile.machine ops).expand
      (VM.start (next out.result) (after out log)) (VM.start (.done a) t) := by
  rw [VM.execution_iff,Runs.bind_iff]
  constructor
  · rintro ⟨c,u,first,last⟩
    obtain ⟨tr,ran,rfl,rfl⟩ := Profile.bounded_iff.mp first
    exact ⟨tr,run_iff.mpr ran,VM.execution_iff.mpr last⟩
  · rintro ⟨tr,first,last⟩
    exact ⟨_,_,VM.execution_iff.mp (first log),VM.execution_iff.mp last⟩

/-- The same segment can run with a particular closure implementation.
The obligation is pointwise on every possible call and heap. -/
theorem with_closure {F : Type} {body : Entry.Body S F} {fn : F}
    (works : Entry.Implements body fn ops) :
    Bounded ops h r cap out ↔ ∀ log,
      VM.Trace (Entry.machine body).expand (VM.start (Entry.invoke fn ops r cap) ⟨h,log⟩)
        (VM.start (.done out.result) (after out log)) := by
  exact forall_congr' fun _ => (Entry.trace_iff works).symm

end JsProof.JSCert.Registered.CallbackSegment
