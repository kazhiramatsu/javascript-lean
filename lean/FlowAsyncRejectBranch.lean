import FlowAsyncRejectCascade

/-! A separate catch needs a real forwarding reaction. The two-argument
    then observes the incoming rejection on its first reaction. In both
    cases the observer inspects the actual head before it can retry. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncRejectComposition
open AsyncDelegate (Frame Client Machine Step Store Turn Moves)
open AsyncReject (Link Listener reason retry)
open AsyncDelegateComposition (World System Code expansion)
open Flow (Runs)

open AsyncReject (replies jobs handlerTag)
open AsyncDelegateComposition (rejectionClient turns)
variable {sys : System} {s t : Machine} {h : Store} {w v : World}
  {p : AsyncReject.Program} {frame : Frame} {client : Client}

def extra (l : Listener) (base : Nat) : List Step :=
  match l with
  | .separate => [⟨.reaction (.first,.rejected reason),[.settle base (.rejected reason)]⟩]
  | .inlineThen _ => []

def tailSteps (l : Listener) (base : Nat) (ok : Bool) : List Step :=
  match l with
  | .separate => (replies l base ok).tail
  | .inlineThen _ => replies l base ok

def waiting (p : AsyncReject.Program) : List Step :=
  jobs p.source.links reason ++ extra p.listener p.source.base

def remaining (p : AsyncReject.Program) (c : Client) :=
  tailSteps p.listener p.source.base (retry c)

theorem plan_split :
    AsyncReject.plan p.source p.listener (retry client) = waiting p ++ remaining p client := by
  rw [AsyncReject.plan,waiting,remaining,List.append_assoc]
  cases p.listener <;> cases retry client <;> rfl

theorem tail_head (l : Listener) (base : Nat) (ok : Bool) :
    ∃ ops rest, tailSteps l base ok =
      ⟨.reaction (handlerTag l,.rejected reason),ops⟩ :: rest := by
  cases l <;> cases ok <;> exact ⟨_,_,rfl⟩

theorem ready (run : AsyncDelegate.Runs s (remaining p client) t) :
    ∃ tail, turns s = .reaction (handlerTag p.listener,.rejected reason) :: tail := by
  rw [remaining] at run
  obtain ⟨ops,steps,front⟩ := tail_head p.listener p.source.base (retry client)
  rw [front] at run
  cases run with
  | next one _ =>
    cases one with
    | reaction host first _ =>
      rw [turns,host,first,List.map_cons]
      exact ⟨_,rfl⟩

def route (p : AsyncReject.Program) : Code Unit :=
  (propagate p.source.links reason).bind fun _ =>
    Flow.Series.compile tick (extra p.listener p.source.base)

theorem route_iff : Runs sys (route p) ⟨h,s,[]⟩ () w ↔
    ∃ u, AsyncDelegate.Runs s (waiting p) u ∧ w = ⟨h,u,[]⟩ := by
  rw [route,Runs.bind_iff]
  constructor
  · rintro ⟨_,_,active,rest⟩
    obtain ⟨u,run,rfl⟩ := propagate_iff.mp active
    obtain ⟨t,steps,eq⟩ := segment_iff.mp rest
    exact ⟨t,append_runs.mpr ⟨u,run,steps⟩,eq⟩
  · rintro ⟨_,run,rfl⟩
    obtain ⟨u,chain,tail⟩ := append_runs.mp run
    exact ⟨(),_,propagate_iff.mpr ⟨u,chain,rfl⟩,segment_iff.mpr ⟨_,tail,rfl⟩⟩

def observer (p : AsyncReject.Program) (frame : Frame) : Code Client :=
  peek (.reaction (handlerTag p.listener,.rejected reason)) <|
    rejectionClient p.expected none .reason (AsyncReject.closed frame)

theorem observer_iff : Runs sys (observer p frame) v client w ↔
    (∃ tail, turns v.machine = .reaction (handlerTag p.listener,.rejected reason) :: tail) ∧
    AsyncReject.client p frame = some client ∧ v = w := by
  rw [observer,peek_iff,AsyncReject.result,Option.some.injEq]
  apply and_congr_right
  intro _
  rw [rejectionClient,Runs.read_iff]
  cases p.expected with
  | reason =>
    dsimp only
    rw [ite_eq_left (show (AsyncDelegate.rejection .reason none .reason
      v.heap.extra.calls).all AsyncDelegate.Assertion.holds = true from rfl),Runs.bind_iff]
    constructor
    · rintro ⟨pair,_,ask,done⟩
      obtain ⟨eq,rfl⟩ := AsyncDelegateComposition.pure_iff.mp ask
      cases eq
      exact Runs.done_iff.mp done
    · rintro ⟨rfl,rfl⟩
      exact ⟨_,_,AsyncDelegateComposition.pure_iff.mpr ⟨rfl,rfl⟩,.done⟩
  | typeError => exact Runs.done_iff

end JsProof.Test262.AsyncRejectComposition
