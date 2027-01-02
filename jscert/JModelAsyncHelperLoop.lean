import JModelAsyncHelperProbes

/-!
A rejected pull reaches its handler immediately. A successful nonterminal pull takes the break branch and awaits the adapter return before checking counters.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.Helper
open Test262 Flow.Linear FromSyncComposition
open AsyncFromHelpers (World Kind Log Site first adopt waiting succeed failure)
open AsyncFromHelpers (Probe checks observe checkAll exitLoop)

def close (p : AsyncFromHelpers.Program) (src dst : Nat) (out : Async.Outcome) : Task :=
  .read fun s => fetch (s.answer src out) fun r =>
    match r with
    | .reject _ => settle dst out
    | .item _ _ => finishLoop p dst

theorem close_eq (p : AsyncFromHelpers.Program) (s : World) (src dst : Nat) (out : Async.Outcome) :
    store (close p src dst out) s = AsyncFromHelpers.closeLoop p s src dst out := by
  rw [close,store_read,store_fetch,AsyncFromHelpers.closeLoop]
  cases s.answer src out with
  | none => rfl
  | some r =>
    cases r with
    | reject => exact settle_eq _ _ _
    | item => exact finish_eq _ _ _

def next (p : AsyncFromHelpers.Program) (src dst : Nat) (out : Async.Outcome) : Task :=
  match p.scenario with
  | .loop loop =>
    .read fun s => fetch (s.answer src out) fun r =>
      match r with
      | .reject e =>
        match loop with
        | .trap expected =>
          .write {s with extra := {s.extra with caught := true}}
            (examine (finishLoop p dst) (settle dst failure)
              [.rejection e.value (.scalar (.text expected))])
        | _ => settle dst out
      | .item _ true => finishLoop p dst
      | .item _ false =>
        match loop with
        | .exit counted =>
          let t := if counted then {s with extra := {s.extra with iterations := s.extra.iterations+1}}
            else s
          .write t (submitTo exitLoop (AsyncFromSync.adapter p.g.iter exitLoop) dst .close)
        | _ => .blocked "unbounded iteration"
  | _ => .blocked "missing loop"

theorem next_eq (p : AsyncFromHelpers.Program) (s : World) (src dst : Nat) (out : Async.Outcome) :
    store (next p src dst out) s = AsyncFromHelpers.stepLoop p s src dst out := by
  unfold next AsyncFromHelpers.stepLoop
  cases p.scenario with
  | direct | resumed => rfl
  | loop l =>
    dsimp only
    rw [store_read,store_fetch]
    cases s.answer src out with
    | none => rfl
    | some r =>
      cases r with
      | item v d =>
        cases d with
        | true => exact finish_eq _ _ _
        | false =>
          cases l with
          | empty | trap => rfl
          | exit => exact submitTo_eq _ _ _ _ _
      | reject e =>
        cases l with
        | empty | exit => exact settle_eq _ _ _
        | trap expected =>
          dsimp only [Option.bind_eq_bind,Option.bind]
          rw [store_write,examine,store_prefix (modify_eq _ _)]
          cases (Probe.rejection e.value (.scalar (.text expected))).ok with
          | true => exact finish_eq _ _ _
          | false => exact settle_eq _ _ _

def after (p : AsyncFromHelpers.Program) (dst : Nat) (out : Async.Outcome) : Task :=
  match out with
  | .rejected _ => settle dst out
  | .fulfilled _ =>
    let success : Task := match p.scenario with
      | .direct _ => settle dst succeed
      | .resumed _ _ => (request p.g first).bind fun req => on req dst .terminal
      | .loop _ => .blocked "unexpected assertion"
    .read fun s => examine success (settle dst failure) (checks p s)

theorem after_eq (p : AsyncFromHelpers.Program) (s : World) (dst : Nat) (out : Async.Outcome) :
    store (after p dst out) s = AsyncFromHelpers.afterCheck p s dst out := by
  unfold after AsyncFromHelpers.afterCheck
  cases out with
  | rejected => exact settle_eq _ _ _
  | fulfilled =>
    dsimp only
    rw [store_read,examine_eq]
    generalize checkAll s (checks p s) = pair
    obtain ⟨ok,t⟩ := pair
    cases ok with
    | false => exact settle_eq _ _ _
    | true =>
      cases p.scenario with
      | loop => rfl
      | direct => exact settle_eq _ _ _
      | resumed =>
        dsimp only
        rw [store_bind,request_eq]
        cases t.request p.g first with
        | none => rfl
        | some => exact on_eq _ _ _ _

end JsProof.JSCert.Registered.Helper
