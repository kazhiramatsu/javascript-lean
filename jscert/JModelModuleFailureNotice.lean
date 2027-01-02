import JModelModuleFailureSeries

/-!
The overall asyncTest notification is a different queue from each
assertion's reaction queue. The fulfillment handler records one empty
argument list and resolves its own promise.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.FailureNotice
open Test262 Test262.DynamicErrored
open FailureSeries (Executes)
open FailureCache (Fault)
open DynamicActive (Tasks)
open ModuleDynamic (returned)
open Flow (Runs)
open Flow.Linear (Code machine effect fetch)
variable {f : Fault} {p : DynamicErrored.Program} {timing : Nat → Bool}
  {s : Session} {t : Tasks} {calls : List (List Async.Value)}

def hook : Code Tasks Unit :=
  .read fun e => fetch (e.alloc.alloc.subscribe 0 ()) fun u => .write u (.done ())

def settle (i : Nat) : Code Tasks Unit :=
  .read fun e => fetch (e.settle i returned) fun u => .write u (.done ())

def finish : Code Tasks (List (List Async.Value)) :=
  hook.bind fun _ =>
    (settle 0).bind fun _ =>
      .read fun e =>
        match e.queue with
        | [((),.fulfilled _)] =>
          .write {e with queue := []} ((settle 1).bind fun _ => .done [[]])
        | _ => .blocked "missing completion callback"

theorem finish_iff : Runs machine finish {} calls t ↔ notify = some (calls,t) := by
  rw [Flow.Linear.runs_iff]
  rfl

theorem notified (h : Runs machine finish {} calls t) :
    calls = [[]] ∧ t.lookup 1 = some (.settled returned) ∧ t.unhandled = [] ∧ t.queue = [] := by
  let final : Tasks := (notify.map Prod.snd).getD {}
  have done : notify = some ([[]],final) := rfl
  obtain ⟨args,eq⟩ := Prod.mk.inj (Option.some.inj ((finish_iff.mp h).symm.trans done))
  rw [args,eq]
  exact ⟨rfl,rfl,rfl,rfl⟩

def Client (p : DynamicErrored.Program) (f : Fault) (timing : Nat → Bool)
    (s : Session) (t : Tasks) :=
  Executes p.path (some f) timing 0 (p.more+2) {} s ∧ Runs machine finish {} [[]] t

theorem client_iff : Client p f timing s t ↔
    client p f timing = some (.scalar .undef,s,[[]],t) := by
  rw [Client,FailureSeries.initial_iff,finish_iff,client]
  constructor
  · rintro ⟨seq,done⟩
    exact Objects.Assign.bind_some_iff.mpr ⟨_,seq,
      Objects.Assign.bind_some_iff.mpr ⟨_,done,rfl⟩⟩
  · intro h
    obtain ⟨u,seq,h⟩ := Objects.Assign.bind_some_iff.mp h
    obtain ⟨⟨seen,tasks⟩,done,h⟩ := Objects.Assign.bind_some_iff.mp h
    cases h
    exact ⟨seq,done⟩

theorem clean {msg} (h : Client p (cause msg) timing s t) :
    Clean p.path msg timing (p.more+2) s := by
  have post := FailureSeries.history h.1
  refine ⟨post,?_,?_,?_,⟨t,finish_iff.mp h.2,(notified h.2).2⟩⟩ <;> rw [post.memo]
  · rfl
  · rfl
  · exact ⟨rfl,rfl⟩

end JsProof.JSCert.Registered.FailureNotice
