import FlowAsyncEdgePlan
import FlowAsyncRequestsAssert
import Test262AsyncGeneratorRequestsRules

/-!
Route a promise job only to a live request or aggregate slot. An
aggregate rejection propagates even with other slots outstanding.
Every accepted dispatch appends the source site and then commits the
emitted commands on the shared promise store.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncRequestsComposition
open AsyncGeneratorRequests
open Flow.Linear (Code effect machine expansion fetch insist isolate)
open Flow (Runs)

def collect (s : Actor) (slot child cap : Nat) (r : Async.Outcome) : Code World Batch :=
  .read fun _ =>
    let slots := s.log.waiting.erase slot
    let next := Actor.mk s.stream {s.log with waiting := slots}
    let done : Ops := [.settle child Async.unitResult]
    match r with
    | .rejected e => .done (next,.settle cap (.rejected e) :: done)
    | .fulfilled _ =>
      if slots.isEmpty then .done (next,.settle cap (.fulfilled (.object 1)) :: done)
      else .done (next,done)

theorem collect_eq (s slot child cap r w) :
    effect (collect s slot child cap r) w = some (gather s slot child cap r,w) := by
  cases r with
  | rejected => rfl
  | fulfilled =>
    rw [collect,effect,gather]
    dsimp only
    cases (s.log.waiting.erase slot).isEmpty <;> rfl

def handler (f : Nat) (s : Actor) : Job → Code World Batch
  | (.resume _ id,r) =>
    (isolate s.stream (resume f id r)).bind fun (ops,t) => .done (⟨t,s.log⟩,ops)
  | (.callback child c,r) =>
    fetch (inspect s c.request r) fun (v,d) => observe f s child c v d
  | (.awaitValue cap x xs,r) =>
    fetch (inspect s x.request r) fun (v,d) => choose s cap x xs v d
  | (.collect slot child cap,r) =>
    fetch (guard (s.log.waiting.contains slot)) fun _ => collect s slot child cap r
  | (.finish _ child path,r) => .done (report s child path r)

theorem handler_eq (f s j w) :
    effect (handler f s j) w = (dispatch f s j).map (fun out => (out,w)) := by
  obtain ⟨tag,r⟩ := j
  cases tag with
  | resume _ id =>
    rw [handler,Flow.Linear.sequence,Flow.Linear.isolate_eq,resume_eq,dispatch]
    rcases s.stream.resume f id r with _|⟨_,_⟩ <;> rfl
  | callback child c =>
    rw [handler,dispatch]
    rcases inspect s c.request r with _|⟨v,d⟩
    · rfl
    · exact observe_eq _ _ _ _ _ _ _
  | awaitValue cap x xs =>
    rw [handler,dispatch]
    rcases inspect s x.request r with _|⟨v,d⟩
    · rfl
    · exact choose_eq _ _ _ _ _ _ _
  | collect slot =>
    rw [handler,dispatch]
    cases (guard (s.log.waiting.contains slot) : Option Unit) with
    | none => rfl
    | some => exact collect_eq _ _ _ _ _ _
  | finish => rfl

def job (f : Nat) (s : AsyncGeneratorRequests.State) (j : Job) :
    Code World (AsyncGeneratorRequests.State × Ops) :=
  (handler f s.actor j).bind fun (updated,ops) =>
    .done (⟨updated,s.history ++ [site j]⟩,ops)

theorem job_eq (f s j w) :
    effect (job f s j) w = (advance f s j).map (fun out => (out,w)) := by
  rw [job,Flow.Linear.sequence,handler_eq,advance]
  rcases dispatch f s.actor j with _|⟨_,_⟩ <;> rfl

theorem job_iff {f s j w t ops u} :
    Runs machine (job f s j) w (t,ops) u ↔ Reaction f s j t ops ∧ w = u := by
  rw [Flow.Linear.runs_iff,job_eq,← reaction_iff]
  cases advance f s j with
  | none => exact ⟨fun h => (nomatch h),fun h => nomatch h.1⟩
  | some => rw [Option.map_some,Option.some.injEq,Prod.mk.injEq,Option.some.injEq]

def plans (p : Client) : AsyncEdgeComposition.Plans p.driver where
  start := start p
  next := job
  start_eq w := start_eq p w
  next_eq := job_eq

abbrev implementation (p : Client) := (plans p).implementation

end JsProof.Test262.AsyncRequestsComposition
