import FlowAsyncRejectStart

/-! The first matching rejection handler chooses whether to call next
    again. Its real pending reactions are drained with the delegate
    scheduler. A separate catch is not a host notification. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncRejectComposition
open AsyncDelegate (Frame Client Machine Step Store Turn Moves)
open AsyncReject (Link Listener reason retry)
open AsyncDelegateComposition (World System Code expansion)
open Flow (Runs)

open AsyncDelegateComposition (scheduler drain_complete Idle)
abbrev vm := Flow.plain expansion
variable {s t : Machine} {h : Store} {w : World} {steps : List Step} {history : List Turn}
  {p : AsyncReject.Program} {frame : Frame} {client : Client}

def drain (steps : List Step) : Code (List Turn) :=
  .read fun w =>
    .write {w with pending := steps} <|
      scheduler.drain.bind fun seen =>
        .read fun last => check last.pending.isEmpty (.done seen)

theorem drain_iff : Runs vm (drain steps) ⟨h,s,[]⟩ history w ↔
    ∃ t, AsyncDelegate.Runs s steps t ∧ Idle t ∧ history = steps.map Step.turn ∧
      w = ⟨h,t,[]⟩ := by
  rw [drain,Runs.read_iff,Runs.write_iff,Runs.bind_iff]
  constructor
  · rintro ⟨seen,u,run,rest⟩
    rw [Runs.read_iff,check_iff,List.isEmpty_iff] at rest
    obtain ⟨done,result⟩ := rest
    cases result
    obtain ⟨order,shape,jobs,idle⟩ := drain_complete.mp ⟨run,done⟩
    exact ⟨_,jobs,idle,order,shape⟩
  · rintro ⟨t,jobs,idle,rfl,rfl⟩
    exact ⟨_,_,(drain_complete.mpr ⟨rfl,rfl,jobs,idle⟩).1,.read (check_iff.mpr ⟨rfl,.done⟩)⟩

def schedule (p : AsyncReject.Program) (c : Client) :=
  AsyncReject.plan p.source p.listener (retry c)

def receive (p : AsyncReject.Program) (frame : Frame) : Code (Client × List Turn) :=
  (route p).bind fun _ =>
    (observer p frame).bind fun c =>
      (drain (remaining p c)).bind fun seen => .done (c,(waiting p).map Step.turn ++ seen)

theorem receive_iff :
    Runs vm (receive p frame) ⟨h,s,[]⟩ (client,history) w ↔
      AsyncReject.client p frame = some client ∧
      ∃ t, AsyncDelegate.Runs s (schedule p client) t ∧ Idle t ∧
        history = (schedule p client).map Step.turn ∧ w = ⟨h,t,[]⟩ := by
  rw [receive,Runs.bind_iff,schedule,plan_split,List.map_append]
  constructor
  · rintro ⟨_,u,pre,rest⟩
    obtain ⟨mid,chain,rfl⟩ := route_iff.mp pre
    obtain ⟨c,v,check,rest⟩ := Runs.bind_iff.mp rest
    obtain ⟨_,got,rfl⟩ := observer_iff.mp check
    obtain ⟨replies,_,post,done⟩ := Runs.bind_iff.mp rest
    cases done
    obtain ⟨last,jobs,idle,eq,rfl⟩ := drain_iff.mp post
    exact ⟨got,last,append_runs.mpr ⟨mid,chain,jobs⟩,idle,by rw [eq],rfl⟩
  · rintro ⟨got,t,run,idle,rfl,rfl⟩
    obtain ⟨mid,chain,jobs⟩ := append_runs.mp run
    exact ⟨(),_,route_iff.mpr ⟨mid,chain,rfl⟩,Runs.bind_iff.mpr
      ⟨client,_,observer_iff.mpr ⟨ready jobs,got,rfl⟩,Runs.bind_iff.mpr
        ⟨_,_,drain_iff.mpr ⟨_,jobs,idle,rfl,rfl⟩,.done⟩⟩⟩

def notice (l : Listener) (turn : Turn) : Option Async.Value :=
  AsyncReject.report l ⟨turn,[]⟩

theorem reports (l : Listener) (xs : List Step) :
    (xs.map Step.turn).filterMap (notice l) = xs.filterMap (AsyncReject.report l) := by
  induction xs with
  | nil => rfl
  | cons step tail ih =>
    obtain ⟨job,ops⟩ := step
    rw [List.map_cons,List.filterMap_cons,List.filterMap_cons,ih]
    rfl

end JsProof.Test262.AsyncRejectComposition
