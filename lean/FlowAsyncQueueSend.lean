import FlowAsyncEdgePlan
import Test262AsyncGeneratorQueueSubmission

/-!
The external promise, if present, gets id zero. A generator invocation
allocates its own promise, executes the immediate part of the request,
subscribes the client and final callbacks, then calls any saved resolver.
The command stream is executed by AsyncEdgeComposition.install.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncQueueComposition
open AsyncGeneratorQueue
open Flow.Linear (Code effect machine expansion fetch insist)
open Flow (Runs)

abbrev Client := AsyncGeneratorQueue.Program
abbrev Log := AsyncGeneratorQueue.Trace

def emit (fresh id : Nat) (command : Command) : Code World (Nat × Effects) :=
  .read fun _ => match command with
  | .answer _ r => .done (fresh,[.settle id (r.result id)])
  | .pause .external _ => .done (fresh,[.on 0 (.resume id)])
  | .pause (.scalar v) _ =>
    .done (fresh+1,[.alloc,.settle fresh (.fulfilled (.scalar v)),.on fresh (.resume id)])

theorem emit_eq (fresh id : Nat) (command : Command) (w : World) :
    effect (emit fresh id command) w =
      some ((command.next fresh,command.ops fresh id),w) := by
  cases command with
  | answer => rfl
  | pause src => cases src <;> rfl

def request (fresh : Nat) (c : Cursor) (s : Log) : List Link → Code World Batch
  | [] => .done (⟨.idle c,s⟩,[])
  | l :: rest =>
    let step := beginRequest fresh c l.request
    (emit (fresh+1) fresh step.command).bind fun (child,ops) =>
      .read fun _ =>
        .done (step.submit fresh s.open l rest,.alloc :: (ops ++ listeners fresh child l rest))

theorem request_eq (fresh : Nat) (c : Cursor) (s : Log) (links : List Link) (w : World) :
    effect (request fresh c s links) w = some (submit fresh c s links,w) := by
  cases links with
  | nil => rfl
  | cons =>
    rw [request,Flow.Linear.sequence,emit_eq]
    rfl

theorem submission_iff {fresh c s links w a ops u} :
    Runs machine (request fresh c s links) w (a,ops) u ↔
      Submission fresh c s links a ops ∧ w = u := by
  rw [Flow.Linear.runs_iff,request_eq,Option.some.injEq,Prod.mk.injEq,submit_iff]

def start (p : Client) : Code World Batch :=
  .read fun _ => match p.setup.promise with
  | .none => request 0 (.start p.body) {} p.links
  | _ => (request 1 (.start p.body) {} p.links).bind fun out =>
    .done (out.1,.alloc :: out.2)

theorem start_eq (p : Client) (w : World) :
    effect (start p) w = some (p.launch,w) := by
  rw [start,effect,AsyncGeneratorQueue.Program.launch]
  cases p.setup.promise with
  | none => exact request_eq _ _ _ _ _
  | pending | resolver => rw [Flow.Linear.sequence,request_eq]; rfl

theorem initial {p w a ops u} :
    Runs machine (start p) w (a,ops) u ↔ Initial p a ops ∧ w = u := by
  rw [Flow.Linear.runs_iff,start_eq,Option.some.injEq,Prod.mk.injEq,initial_iff]

end JsProof.Test262.AsyncQueueComposition
