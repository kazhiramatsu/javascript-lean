import FlowLinearIsolate
import Test262DynamicErrored

/-!
Project the isolated queue used by throwsAsync. Adoption and settlement
can occur in either supported order. Forwarding, constructor inspection,
resolution and resumption remain separate transitions.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.FailureChecks
open Test262 Test262.DynamicErrored
open ModuleDynamic (returned assertionFailed)
open Flow (Runs)
open Flow.Linear (Code effect machine fetch insist isolate)
open Async (Outcome)
variable {W A : Type}

def tick (update : Engine → Option Engine) (next : Code Engine A) : Code Engine A :=
  .read fun s => fetch (update s) fun t => .write t next

theorem tick_eq (update : Engine → Option Engine) (next : Code Engine A) (s : Engine) :
    effect (tick update next) s = (update s >>= effect next) := by
  rw [tick,effect]
  cases update s <;> rfl

def subscribe (early : Bool) (r : Outcome) (next : Code Engine A) : Code Engine A :=
  fetch DynamicErrored.start fun e =>
    .write e (if early then tick (fun s => s.settle 1 r) (tick adopt next)
      else tick adopt (tick (fun s => s.settle 1 r) next))

theorem subscribe_eq (early : Bool) (r : Outcome) (next : Code Engine A) (s : Engine) :
    effect (subscribe early r next) s = (launch early r >>= effect next) := by
  rw [subscribe,launch]
  cases DynamicErrored.start with
  | none => rfl
  | some e =>
    cases early with
    | false =>
      change effect (tick adopt (tick (fun s => s.settle 1 r) next)) e = _
      change _ = ((adopt e >>= fun t => t.settle 1 r) >>= effect next)
      rw [tick_eq]
      cases adopt e with
      | none => rfl
      | some t => exact tick_eq (fun q => q.settle 1 r) next t
    | true =>
      change effect (tick (fun s => s.settle 1 r) (tick adopt next)) e = _
      change _ = ((e.settle 1 r >>= adopt) >>= effect next)
      rw [tick_eq]
      cases e.settle 1 r with
      | none => rfl
      | some t => exact tick_eq adopt next t

def finish : Code Engine Outcome :=
  .read fun s => fetch (resume s) fun report => .write report.state (.done report.answer)

def jobs (h : Heap) (early : Bool) (r : Outcome) : Code Engine Outcome :=
  insist (validPromise h) <| subscribe early r <|
    tick forward <| tick (predicate h) <| tick DynamicErrored.complete finish

theorem jobs_eq (h : Heap) (early : Bool) (r : Outcome) :
    effect (jobs h early r) {} = (throwsAsync h early r).map (fun rep => (rep.answer,rep.state)) := by
  rw [jobs,throwsAsync,prepare]
  cases validPromise h with
  | false => rfl
  | true =>
    change effect (subscribe early r _) {} = _
    change _ = (((launch early r >>= forward) >>= fun x => predicate h x >>= fun y => DynamicErrored.complete y >>= resume).map (fun rep => (rep.answer,rep.state)))
    rw [subscribe_eq]
    cases launch early r with
    | none => rfl
    | some first =>
      change effect (tick forward _) first = _
      rw [tick_eq]
      dsimp only [Option.bind_eq_bind,Option.bind_some]
      cases forward first with
      | none => rfl
      | some second =>
        change effect (tick (predicate h) _) second = _
        rw [tick_eq]
        dsimp only [Option.bind_eq_bind,Option.bind_some]
        cases predicate h second with
        | none => rfl
        | some third =>
          change effect (tick DynamicErrored.complete _) third = _
          rw [tick_eq]
          dsimp only [Option.bind_eq_bind,Option.bind_some]
          cases DynamicErrored.complete third with
          | none => rfl
          | some final =>
            change effect finish final = _
            rw [finish,effect]
            dsimp only [Option.bind_eq_bind,Option.bind_some]
            cases resume final <;> rfl

def test (h : Heap) (early : Bool) (r : Outcome) : Code W Report :=
  (isolate {} (jobs h early r)).bind fun (answer,state) => .done ⟨answer,state⟩

theorem test_eq (h : Heap) (early : Bool) (r : Outcome) (w : W) :
    effect (test h early r) w = (throwsAsync h early r).map (fun report => (report,w)) := by
  rw [test,Flow.Linear.sequence,Flow.Linear.isolate_eq,jobs_eq]
  cases throwsAsync h early r <;> rfl

theorem test_iff {h : Heap} {early : Bool} {r : Outcome} {w z : W} {a : Report} :
    Runs machine (test h early r) w a z ↔ throwsAsync h early r = some a ∧ w = z := by
  rw [Flow.Linear.runs_iff,test_eq]
  cases throwsAsync h early r with
  | none => exact ⟨fun bad => (nomatch bad),fun bad => nomatch bad.1⟩
  | some => exact ⟨fun eq => by cases eq; exact ⟨rfl,rfl⟩,
      fun ⟨eq,same⟩ => by cases eq; cases same; rfl⟩

theorem fulfillment_fails (message : Values.Text) (early : Bool) (w : W) :
    ∃ a, Runs machine (test (cause message).heap early returned) w a w ∧
      Observed returned assertionFailed a := by
  obtain ⟨a,run,result⟩ := fulfilled message early
  exact ⟨a,test_iff.mpr ⟨run,rfl⟩,result⟩

end JsProof.JSCert.Registered.FailureChecks
