import FlowAsyncRequestsStream
import Test262AsyncGeneratorRequestsBudget

/-!
Three immediate submissions, reentry from the running body and a
counter check before launch. The listener registrations precede the
release of a saved resolver. The two additional calls on the eager path
do not reenter the suspended generator.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncRequestsComposition
open AsyncGeneratorRequests
open Flow.Linear (Code effect machine expansion fetch insist isolate)
open Flow (Runs)

abbrev Client := AsyncGeneratorRequests.Program

def three : Code Frame Ops :=
  (submit 0).bind fun a => (submit 2).bind fun b => (submit 3).bind fun c =>
    .done (a ++ b ++ c)

theorem three_eq (p : Producer) : effect three (initial p) = some (eager p).swap := by
  rw [three,Flow.Linear.sequence,submit_eq]
  dsimp only [Bind.bind,Option.bind]
  rw [Flow.Linear.sequence,submit_eq]
  dsimp only [Bind.bind,Option.bind]
  rw [Flow.Linear.sequence,submit_eq]
  rfl

theorem waiting {p s ops} (h : Runs machine three (initial p) ops s) :
    s.buffer.pending = [0,2,3] ∧ s.buffer.delivered = [] ∧ s.executing = true ∧ s.Ordered := by
  rw [Flow.Linear.runs_iff,three_eq] at h
  have eq : (eager p).1 = s := congrArg Prod.snd (Option.some.inj h)
  rw [← eq]
  obtain ⟨a,b,c⟩ := eager_pending p
  exact ⟨a,b,c,eager_ordered p⟩

def subscribe (p : Producer) (log : Log) (ops : Ops) : Code World Batch :=
  (isolate (initial p) three).bind fun (calls,after) =>
    .read fun _ =>
      let release := after.release
      .done (⟨release.1,log⟩,calls ++ ops ++ release.2)

theorem subscribe_eq (p log ops w) :
    effect (subscribe p log ops) w =
      some ((⟨(eager p).1.release.1,log⟩,(eager p).2 ++ ops ++ (eager p).1.release.2),w) := by
  rw [subscribe,Flow.Linear.sequence,Flow.Linear.isolate_eq,three_eq]
  rfl

def nested (xs : Pair) (callbacks : Triple Fields) : Code World Batch :=
  (isolate (operating xs) (submit 1)).bind fun (ops,inner) =>
    let prior := watch 2 ⟨1,1,callbacks.second,.reentrant⟩ ++ finish 1 2 3 .catchOnly
    (isolate {inner with marked := true} (pump 4)).bind fun (body,next) =>
      let handlers := watch 5 ⟨0,0,callbacks.first,.early callbacks.third⟩ ++ finish 0 5 6 .catchOnly
      .done (⟨next,{}⟩,.alloc :: (ops ++ prior ++ body ++ handlers))

theorem nested_eq (xs callbacks w) :
    effect (nested xs callbacks) w = some (beginNested xs callbacks,w) := by
  rw [nested,Flow.Linear.sequence,Flow.Linear.isolate_eq,submit_eq]
  dsimp only [Bind.bind,Option.bind,Option.map]
  rw [Flow.Linear.sequence,Flow.Linear.isolate_eq,pump_eq]
  rfl

def beginClient : Client → Code World Batch
  | .joined p callbacks => subscribe p {waiting := [0,1,2]} (aggregate callbacks)
  | .nested xs callbacks => nested xs callbacks
  | .waiting before after selections =>
    let stream := initial .deferred
    let test : Check := ⟨scalar stream.counter,.scalar before⟩
    let log : Log := {witnesses := [test]}
    .read fun _ =>
      if test.ok then subscribe .deferred log (awaitClient after selections)
      else .done (⟨stream,log⟩,[])

theorem beginClient_eq (p : Client) (w : World) :
    effect (beginClient p) w = some (p.start,w) := by
  cases p with
  | joined => exact subscribe_eq _ _ _ _
  | nested => exact nested_eq _ _ _
  | waiting before =>
    rw [beginClient,effect,AsyncGeneratorRequests.Program.start,beginWaiting]
    dsimp only
    cases (Check.mk (scalar (initial .deferred).counter) (.scalar before)).ok with
    | false => rfl
    | true => exact subscribe_eq _ _ _ _

def start (p : Client) : Code World (AsyncGeneratorRequests.State × Ops) :=
  (beginClient p).bind fun (actor,ops) => .done (⟨actor,[]⟩,ops)

theorem start_eq (p w) : effect (start p) w = some (launch p,w) := by
  rw [start,Flow.Linear.sequence,beginClient_eq]
  rfl

end JsProof.Test262.AsyncRequestsComposition
