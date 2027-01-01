import FlowAsyncRejectDrain

/-! The execution before the host verdict retains missed notifications
    and unhandled dependent promises. The final checks consume the real
    turn log, including any resumed generator and second request. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncRejectComposition
open AsyncDelegate (Frame Client Machine Step Store Turn Moves)
open AsyncReject (Link Listener reason retry)
open AsyncDelegateComposition (World System Code expansion)
open Flow (Runs)

variable {s t : Machine} {h : Store} {w : World} {history : List Turn}
  {p : AsyncReject.Program} {f : Frame} {c : Client}

structure Receipt where
  frame : Frame
  client : Client
  launched : Machine
  history : List Turn

def run (p : AsyncReject.Program) : Code Receipt :=
  (start p).bind fun (frame,first) =>
    (receive p frame).bind fun (client,history) => .done ⟨frame,client,first,history⟩

structure Reached (p : AsyncReject.Program) (f : Frame) (c : Client) (s t : Machine) : Prop where
  entered : AsyncReject.running p = some f
  sync : AsyncReject.sync p f = true
  observed : AsyncReject.client p f = some c
  launched : AsyncReject.launch p.source reason = some s
  steps : AsyncDelegate.Runs s (schedule p c) t

theorem Reached.finished (r : Reached p f c s t) :
    AsyncReject.Finished p.source p.listener (retry c) t := AsyncReject.unique r.launched r.steps

theorem run_iff :
    Runs vm (run p) (initial h) ⟨f,c,s,history⟩ w ↔
      ∃ t, Reached p f c s t ∧ history = (schedule p c).map Step.turn ∧ w = ⟨h,t,[]⟩ := by
  rw [run,Runs.bind_iff]
  constructor
  · rintro ⟨⟨frame,first⟩,_,started,rest⟩
    obtain ⟨entered,sync,launched,rfl⟩ := start_iff.mp started
    obtain ⟨⟨client,seen⟩,_,observed,done⟩ := Runs.bind_iff.mp rest
    cases done
    obtain ⟨got,t,steps,_,eq,post⟩ := receive_iff.mp observed
    exact ⟨t,⟨entered,sync,got,launched,steps⟩,eq,post⟩
  · rintro ⟨t,r,rfl,rfl⟩
    have idle := And.intro r.finished.host r.finished.queue
    exact ⟨(f,s),_,start_iff.mpr ⟨r.entered,r.sync,r.launched,rfl⟩,Runs.bind_iff.mpr
      ⟨(c,_),_,receive_iff.mpr ⟨r.observed,t,r.steps,idle,rfl,rfl⟩,.done⟩⟩

def accept (p : AsyncReject.Program) (r : Receipt) : Code Receipt :=
  .read fun w =>
    check (w.machine.host = none) <|
    check w.machine.tasks.queue.isEmpty <|
    check w.machine.tasks.unhandled.isEmpty <|
    check (r.history.filterMap (notice p.listener) = [Async.undef]) (.done r)

def compile (p : AsyncReject.Program) : Code Receipt := (run p).bind (accept p)

def Trace (h : Store) (p : AsyncReject.Program) (r : Receipt) (w : World) : Prop :=
  Flow.VM.Trace expansion (Flow.VM.start (compile p) (initial h)) (Flow.VM.start (.done r) w)

theorem accept_iff {r d : Receipt} {v : World} :
    Runs vm (accept p r) v d w ↔
      AsyncDelegate.clean v.machine ∧ r.history.filterMap (notice p.listener) = [Async.undef] ∧
        r = d ∧ v = w := by
  rw [accept,Runs.read_iff,check_iff,check_iff,check_iff,check_iff,
    List.isEmpty_iff,List.isEmpty_iff,Runs.done_iff,AsyncDelegate.clean]
  simp only [and_assoc]

theorem trace_iff :
    Trace h p ⟨f,c,s,history⟩ w ↔
      ∃ t, AsyncReject.Execution p f c s t ∧ history = (schedule p c).map Step.turn ∧
        w = ⟨h,t,[]⟩ := by
  rw [Trace,Flow.VM.execution_iff,compile,Runs.bind_iff]
  constructor
  · rintro ⟨r,v,steps,checked⟩
    obtain ⟨clean,notified,rfl,rfl⟩ := accept_iff.mp checked
    obtain ⟨t,run,eq,rfl⟩ := run_iff.mp steps
    change history.filterMap (notice p.listener) = _ at notified
    rw [eq,reports] at notified
    exact ⟨t,⟨run.entered,run.sync,AsyncReject.cascade _ _,run.observed,run.launched,
      run.steps,clean,notified⟩,eq,rfl⟩
  · rintro ⟨t,proof,rfl,rfl⟩
    have seen : ((schedule p c).map Step.turn).filterMap (notice p.listener) = [Async.undef] :=
      (reports _ _).trans proof.delivered.2
    exact ⟨_,_,run_iff.mpr ⟨t,⟨proof.entered,proof.syncOK,proof.observed,proof.started,proof.ran⟩,
      rfl,rfl⟩,accept_iff.mpr ⟨proof.delivered.1,seen,rfl,rfl⟩⟩

def Execution (h : Store) (p : AsyncReject.Program) (f : Frame) (c : Client) (s t : Machine) :=
  ∃ history, Trace h p ⟨f,c,s,history⟩ ⟨h,t,[]⟩

theorem execution_iff : Execution h p f c s t ↔ AsyncReject.Execution p f c s t := by
  constructor
  · rintro ⟨history,run⟩
    obtain ⟨u,proof,_,eq⟩ := trace_iff.mp run
    cases eq
    exact proof
  · exact fun ok => ⟨_,trace_iff.mpr ⟨t,ok,rfl,rfl⟩⟩

theorem execution_fifo (ok : Execution h p f c s t) :
    AsyncDelegateComposition.Drains h s (schedule p c) t := by
  have ran := execution_iff.mp ok
  exact AsyncDelegateComposition.drains_iff.mpr
    ⟨ran.ran,ran.delivered.1.1,ran.delivered.1.2.1⟩

end JsProof.Test262.AsyncRejectComposition
