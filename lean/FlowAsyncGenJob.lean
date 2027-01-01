import FlowAsyncGenBody
import FlowAsyncGenObserver

/-! The scheduler supplies a dequeued job. All result identities,
    phase transitions, streams and done flags are checked against the
    post-dequeue world before any resumption. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncGenComposition
open AsyncGen
open Flow (Runs)

variable {p : AsyncGen.Program} {s t u : World} {sys : System}
  {j : Job} {jobs : List Job}

def event (e : Event) (next : Action) : Action := .read fun w => .write (w.push e) next

theorem event_exact {e : Event} {next : Action} {out : Option World}
    (h : Exact next (s.push e) out) : Exact (event e next) s out :=
  Exact.read (Exact.write h)

def job (p : AsyncGen.Program) : Job → Action
  | (.unwrap adapter v obj done, .fulfilled x) =>
    require (v = x) <| event .unwrap <| .read fun w =>
      .write {w with results := (obj,⟨v,done⟩)::w.results}
        (settle adapter (.fulfilled (.object obj)))
  | (.resume id item,.fulfilled (.object obj)) => .read fun w =>
    require (obj = id ∧ w.phase = .executing) <|
      choose (w.result id) fun r => require (r.done = item.isNone) <|
        event .resume (consume p item)
  | (.delegate id item dest,.fulfilled (.object obj)) => .read fun w =>
    require (obj = id ∧ w.phase = .executing) <|
      choose (w.result id) fun r => require (r.done = item.isNone) (publish dest r)
  | (.receive item,.fulfilled (.object obj)) => .read fun w =>
    require (w.phase = .executing) <| choose (w.result obj) fun r =>
      require (r.done = item.isNone) <|
        require (w.stream = if r.done then .completed else .suspendedYield) <|
          event .resume (consume p item)
  | (.returnValue dest,.fulfilled (.scalar .undef)) => returnValue dest
  | (.adapterClosed id dest,.fulfilled (.object obj)) => .read fun w =>
    require (obj = id ∧ w.phase = .closing) <|
      require (w.result id = some ⟨Async.undef,true⟩) (adapterClosed dest)
  | (.delegateClosed reason,.fulfilled (.object obj)) => .read fun w =>
    require (w.stream = .completed ∧ w.phase = .closing) <|
      require (w.result obj = some ⟨Async.undef,true⟩) <|
        event .closed (finish p.form reason)
  | (.closed id reason,.fulfilled (.object obj)) => .read fun w =>
    require (obj = id ∧ w.phase = .closing) <|
      require (w.result id = some ⟨Async.undef,true⟩) <|
        event .closed (finish p.form reason)
  | (.inspect id,out) => event .inspect (observe id p.observer out)
  | (.done id,.fulfilled v) | (.done id,.rejected v) => event .notify (report id v)
  | _ => .blocked "unexpected async job result"

theorem job_exact (p : AsyncGen.Program) (j : Job) :
    Exact (job p j) s (AsyncGen.handle p s j) := by
  obtain ⟨tag,r⟩ := j
  cases tag with
  | unwrap =>
    cases r with
    | rejected => exact Exact.blocked
    | fulfilled =>
      exact Exact.require _ (event_exact (Exact.read (Exact.write (settle_exact _ _))))
  | resume =>
    cases r with
    | rejected => exact Exact.blocked
    | fulfilled v =>
      cases v with
      | object =>
        exact Exact.read (Exact.require _ (Exact.choose _ fun _ =>
          Exact.require _ (event_exact (consume_exact _ _))))
      | _ => exact Exact.blocked
  | delegate =>
    cases r with
    | rejected => exact Exact.blocked
    | fulfilled v =>
      cases v with
      | object =>
        exact Exact.read (Exact.require _ (Exact.choose _ fun _ =>
          Exact.require _ (publish_exact _ _)))
      | _ => exact Exact.blocked
  | receive =>
    cases r with
    | rejected => exact Exact.blocked
    | fulfilled v =>
      cases v with
      | object =>
        exact Exact.read (Exact.require _ (Exact.choose _ fun _ =>
          Exact.require _ (Exact.require _ (event_exact (consume_exact _ _)))))
      | _ => exact Exact.blocked
  | returnValue =>
    cases r with
    | rejected => exact Exact.blocked
    | fulfilled v =>
      cases v with
      | scalar d =>
        cases d with
        | undef => exact return_exact _
        | _ => exact Exact.blocked
      | _ => exact Exact.blocked
  | adapterClosed =>
    cases r with
    | rejected => exact Exact.blocked
    | fulfilled v =>
      cases v with
      | object => exact Exact.read (Exact.require _ (Exact.require _ (closed_exact _)))
      | _ => exact Exact.blocked
  | delegateClosed | closed =>
    cases r with
    | rejected => exact Exact.blocked
    | fulfilled v =>
      cases v with
      | object =>
        exact Exact.read (Exact.require _ (Exact.require _ (event_exact (finish_exact _ _))))
      | _ => exact Exact.blocked
  | inspect => exact event_exact (observe_exact _ _ _)
  | done => cases r <;> exact event_exact (report_exact _ _)

end JsProof.Test262.AsyncGenComposition
