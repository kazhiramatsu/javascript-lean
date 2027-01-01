import FlowAsyncQueueSend
import Test262AsyncGeneratorQueueObserverRules

/-!
Each resumed await reduces the continuation rank. A successful callback
can submit the next request before its own return settles the child.
A failed check skips that submission, preserving the channel and error
selected by the mismatch rules.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncQueueComposition
open AsyncGeneratorQueue
open Flow.Linear (Code effect machine expansion fetch insist)
open Flow (Runs)

def recv (fresh id : Nat) (s : Log) (l : Link) (rest : List Link)
    (k : Continuation) (r : Async.Outcome) : Code World Batch :=
  .read fun _ =>
    let step := resume id k r
    (emit fresh id step.command).bind fun out =>
      .done (step.submit id s.resumed l rest,out.2)

theorem recv_eq (f id s l rest k r w) :
    effect (recv f id s l rest k r) w = some (deliver f id s l rest k r,w) := by
  rw [recv,effect,Flow.Linear.sequence,emit_eq]
  rfl

theorem decreased {f id s l rest k r w a ops u}
    (run : Runs machine (recv f id s l rest k r) w (a,ops) u) :
    ∃ cmd, a.port = .active id l rest cmd ∧ cmd.rank < k.rank ∧
      a.log.waits = s.waits + 1 ∧ ops = cmd.ops f id := by
  rw [Flow.Linear.runs_iff,recv_eq] at run
  obtain ⟨same,_⟩ := Prod.mk.inj (Option.some.inj run)
  rw [deliver] at same
  cases same
  exact ⟨_,rfl,resume_decreases _ _ _,rfl,rfl⟩

def client (fresh id child : Nat) (s : Log) (c : Cursor)
    (l : Link) (rest : List Link) (r : Response) : Code World Batch :=
  .read fun _ =>
    let seen := s.observe r
    if l.expected.agrees r then
      (request fresh c seen rest).bind fun out =>
        .done (out.1,out.2 ++ [.settle child Async.unitResult])
    else
      let bad := failed id seen l.expected r
      .done (⟨.idle c,{bad.1 with checks := false}⟩,[.settle child bad.2])

theorem client_eq (f id child s c l rest r w) :
    effect (client f id child s c l rest r) w = some (react f id child s c l rest r,w) := by
  rw [client,effect,react]
  dsimp only
  cases l.expected.agrees r with
  | false => rfl
  | true => rw [ite_eq_left rfl,Flow.Linear.sequence,request_eq]; rfl

theorem client_iff {f id child s c l rest r w a ops u} :
    Runs machine (client f id child s c l rest r) w (a,ops) u ↔
    Observe f id child s c l rest r a ops ∧ w = u := by
  rw [Flow.Linear.runs_iff,client_eq,Option.some.injEq,Prod.mk.injEq,observe_iff]

theorem rejected {f id child s c l rest r w a ops u}
    (run : Runs machine (client f id child s c l rest r) w (a,ops) u)
    (miss : r ≠ l.expected.response) :
    a.port = .idle c ∧ a.log.checks = false ∧ ∃ out, ops = [.settle child out] := by
  cases (client_iff.mp run).1 with
  | more eq => exact False.elim (miss eq)
  | failed => exact ⟨rfl,rfl,_,rfl⟩

end JsProof.Test262.AsyncQueueComposition
