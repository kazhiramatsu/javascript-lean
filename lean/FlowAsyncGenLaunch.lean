import FlowAsyncGenPull
import FlowAsyncGenReply
import FlowSeries

/-! Creating an async generator leaves it suspended. Its first next
    pulls through the adapter. Subsequent requests while executing or
    closing are queued without re-entering the body. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncGenComposition
open AsyncGen
open Flow (Runs)

variable {p : AsyncGen.Program} {s t u : World} {sys : System}
  {j : Job} {jobs : List Job}

def enter (form : Form) : Action :=
  .read fun w =>
    let id := w.tasks.fresh
    allocate <| .read fun a =>
      let t := a.push (if form == .generator then .request id else .beginCall)
      .write t <|
        match w.phase with
        | .suspendedStart => .write {t with requests := [id],phase := .executing} pull
        | .executing | .closing =>
          require (form = .generator) <|
            .write {t with requests := w.requests ++ [id]} (.done ())
        | .completed => require (form = .generator) (reply .generator id none)
        | .draining => .blocked "request during drain"

theorem enter_exact (form : Form) : Exact (enter form) s (AsyncGen.request form s) := by
  rw [enter,AsyncGen.request]
  apply Exact.read
  apply allocate_exact
  apply Exact.read
  apply Exact.write
  cases s.phase
  · exact Exact.write pull_exact
  · exact Exact.require _ Exact.stop
  · exact Exact.require _ Exact.stop
  · exact Exact.blocked
  · exact Exact.require _ (reply_exact _ _ _)

theorem queued (busy : s.phase = .executing ∨ s.phase = .closing) :
    ∃ t, Runs sys (enter .generator) s () t ∧ t.requests = s.requests ++ [s.tasks.fresh] ∧
      t.tasks.queue = s.tasks.queue ∧ t.count = s.count ∧ t.remaining = s.remaining ∧
      t.phase = s.phase ∧ t.tasks.lookup s.tasks.fresh = some (.pending []) := by
  obtain ⟨t,run,post⟩ := request_waiting s busy
  exact ⟨t,(enter_exact _).mpr run,post⟩

def requests (forms : List Form) := Flow.Series.compile enter forms

theorem requests_append {xs ys : List Form} :
    Runs sys (requests (xs ++ ys)) s () t ↔
      ∃ mid, Runs sys (requests xs) s () mid ∧ Runs sys (requests ys) mid () t :=
  Flow.Series.append

def start (form : Form) : Action :=
  follow (enter form) <| .read fun w =>
    let dest := w.tasks.fresh
    allocate <| follow (subscribe 0 (.inspect dest)) <|
      allocate (subscribe dest (.done (dest+1)))

theorem start_exact (p : AsyncGen.Program) :
    Exact (start p.form) (fresh p) (AsyncGen.launch p) := by
  unfold start AsyncGen.launch
  apply Exact.follow (enter_exact _)
  intro w
  apply Exact.read
  apply allocate_exact
  apply Exact.follow (subscribe_exact _ _)
  intro t
  exact allocate_exact (subscribe_exact _ _)

end JsProof.Test262.AsyncGenComposition
