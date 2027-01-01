import FlowModuleThenDeliver

/-!
The reference reaction names the remaining queue after executing its
body. The shared FIFO removes the head first. Delivery reads the view,
never the queue, so replacing the queue commutes with delivery. Settlement
still sees all remaining jobs before any new ones.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.ModuleThenComposition
open ModuleThen (State World View Request Reaction Engine Action)
open ModuleDynamic (returned assertionFailed)
open Async (Outcome)
open Flow.Linear (effect fetch insist machine)
open Flow (Runs)

open ModuleThen (namespaceValue namespaceResult completionResult)

def pop (s : State) (rest : List Job) : State := {s with engine.queue := rest}

theorem pop_deliver (r : Request) (s : State) (v : Outcome) (op : ModuleThen.Op)
    (rest : List Job) :
    ModuleThen.deliver r (pop s rest) v op =
      (ModuleThen.deliver r s v op).map (fun pair => (pair.1,pop pair.2 rest)) := by
  have guarded (ok : Bool) :
      (do guard ok; pure (namespaceValue,pop s rest)) =
        (do guard ok; pure (namespaceValue,s) : Option (Outcome × State)).map
          (fun pair => (pair.1,pop pair.2 rest)) := by cases ok <;> rfl
  cases op <;> rw [ModuleThen.deliver,ModuleThen.deliver] <;> dsimp only [pop]
  case publish => exact guarded (v == returned && r.noThen s.view.world)
  case identity | returnNamespace | awaitReturn =>
    exact guarded (v == namespaceValue && r.noThen s.view.world)
  case wrap => cases v == namespaceValue <;> rfl
  case consume =>
    cases v == (if r.program.frame.iterator then namespaceResult else namespaceValue)
    · rfl
    rcases ModuleThen.process r r.program.body s.view with _|⟨u,b⟩ <;> rfl
  case resume | complete | notify => cases (v == returned || v == assertionFailed) <;> rfl
  case checkCount => cases v == assertionFailed <;> cases v == completionResult <;> rfl
  case pass => cases v == returned <;> rfl

def react (r : Request) (s : State) (j : Job) : Option State := do
  let (out,t) ← ModuleThen.deliver r s j.2 j.1.op
  let next ← t.engine.settle j.1.target out
  return {t with engine := next,events := t.events ++ [j.1.op]}

theorem react_pop (r : Request) (s : State) (j : Job) (rest : List Job) :
    react r (pop s rest) j = ModuleThen.react r s j rest := by
  rw [react,pop_deliver,ModuleThen.react]
  rcases ModuleThen.deliver r s j.2 j.1.op with _|⟨v,t⟩ <;> rfl

def handle (r : Request) (j : Job) : Code Unit :=
  (deliver r j.2 j.1.op).bind fun out =>
    (settle j.1.target out).bind fun _ =>
      .read fun s => .write {s with events := s.events ++ [j.1.op]} (.done ())

theorem handle_eq (r : Request) (j : Job) (s : State) :
    effect (handle r j) s = (react r s j).map (Prod.mk ()) := by
  rw [handle,Flow.Linear.sequence,deliver_eq,react]
  rcases ModuleThen.deliver r s j.2 j.1.op with _|⟨v,t⟩
  · rfl
  dsimp only [Option.bind_eq_bind,Option.bind]
  rw [Flow.Linear.sequence,settle_eq]
  cases t.engine.settle j.1.target v <;> rfl

def engine (r : Request) : Reactions.Engine State Job where
  queue s := s.engine.queue
  pop s := pop s s.engine.queue.tail
  handle := react r

def processor (r : Request) : LinearJobs.Processor State Job where
  fifo := engine r
  handle := handle r
  job := by
    intro j s t
    rw [handle_eq]
    change Option.map _ (react r s j) = _ ↔ react r s j = some t
    cases react r s j with
    | none => exact ⟨fun bad => (nomatch bad),fun bad => (nomatch bad)⟩
    | some u => constructor <;> intro eq <;> cases eq <;> rfl

end JsProof.Test262.ModuleThenComposition
