import FlowAsyncQueueReceive
import FlowAsyncEdgeFile
import Test262AsyncGeneratorQueueRules

/-!
Only the pending id can resume this generator. The client also checks
the exact outcome of that request. A terminal callback needs one live
subscription but does not consume any other generator request.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncQueueComposition
open AsyncGeneratorQueue
open Flow.Linear (Code effect machine expansion fetch insist)
open Flow (Runs)

def notify (s : Actor) (child : Nat) (last : Bool) (r : Async.Outcome) : Code World Batch :=
  .read fun _ =>
    let next := {s.log with pending := s.log.pending-1}
    match r with
    | .rejected e =>
      .done (⟨s.port,next.report e⟩,[.settle child Async.unitResult])
    | .fulfilled v =>
      if last then .done (⟨s.port,next.report v⟩,[.settle child Async.unitResult])
      else .done (⟨s.port,next⟩,[.settle child r])

theorem notify_eq (s child last r w) :
    effect (notify s child last r) w = some (terminal s child last r,w) := by
  cases last <;> cases r <;> rfl

def dispatch (fresh : Nat) (s : Actor) : Job → Code World Batch
  | (.resume id,r) =>
    match s.port with
    | .active req l rest (.pause _ k) =>
      fetch (guard (req = id)) fun _ => recv fresh id s.log l rest k r
    | _ => .blocked "generator has no suspended request"
  | (.client id child,r) =>
    match s.port with
    | .active req l rest (.answer c resp) =>
      fetch (guard (req = id)) fun _ =>
        fetch (guard (r = resp.result id)) fun _ => client fresh id child s.log c l rest resp
    | _ => .blocked "no reply"
  | (.finish child last,r) =>
    fetch (guard (s.log.pending > 0)) fun _ => notify s child last r

theorem dispatch_eq (f s j w) :
    effect (dispatch f s j) w = (advance f s j).map (fun out => (out,w)) := by
  obtain ⟨tag,r⟩ := j
  cases tag with
  | resume id =>
    rw [dispatch,advance]
    cases s.port with
    | idle => rfl
    | active req l rest cmd =>
      cases cmd with
      | answer => rfl
      | pause =>
        dsimp only
        cases (guard (req = id) : Option Unit) with
        | none => rfl
        | some => exact recv_eq _ _ _ _ _ _ _ _
  | client id child =>
    rw [dispatch,advance]
    cases s.port with
    | idle => rfl
    | active req l rest cmd =>
      cases cmd with
      | pause => rfl
      | answer c resp =>
        dsimp only
        cases (guard (req = id) : Option Unit) with
        | none => rfl
        | some =>
          cases (guard (r = resp.result id) : Option Unit) with
          | none => rfl
          | some => exact client_eq _ _ _ _ _ _ _ _ _
  | finish => rw [dispatch,advance]; cases (guard (s.log.pending > 0) : Option Unit) with
    | none => rfl
    | some => exact notify_eq _ _ _ _ _

theorem dispatch_iff {f s j w a ops u} :
    Runs machine (dispatch f s j) w (a,ops) u ↔ Reaction f s j a ops ∧ w = u := by
  rw [Flow.Linear.runs_iff,dispatch_eq,← reaction_iff]
  cases advance f s j with
  | none => exact ⟨fun h => (nomatch h),fun h => nomatch h.1⟩
  | some out => rw [Option.map_some,Option.some.injEq,Prod.mk.injEq,Option.some.injEq]

def plans (p : Client) : AsyncEdgeComposition.Plans p.engine where
  start := start p
  next := dispatch
  start_eq w := start_eq p w
  next_eq := dispatch_eq

abbrev implementation (p : Client) := (plans p).implementation

end JsProof.Test262.AsyncQueueComposition
