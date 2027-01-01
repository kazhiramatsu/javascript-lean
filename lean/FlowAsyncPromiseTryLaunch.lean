import FlowAsyncPromiseTrySubscribe

/-!
The launch result determines the capabilities used by later queue
handlers. The starting store is the same for every client. Only the
protected client reserves the extra helper slot before the invocation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncPromiseTryComposition
open AsyncPromiseTry
open PromiseMethod (World Pair Job)
open PromiseMethodComposition (Small)
open Flow.Linear (effect machine expansion fetch insist store)

def prepare : Client → Small Unit
  | .throws => PromiseNative.grant.bind fun _ => .done ()
  | _ => .done ()

theorem prepare_eq (f : File) : store (prepare f.client) initial = some f.before := by
  unfold File.before
  cases f.client <;> rfl

def watch (x : Invocation) (q : Subscription) : Small Context :=
  (attach q.observed).bind fun _ =>
    .done ⟨x,q.checker,q.observed,q.world.fresh⟩

def launch (f : File) : Small Context :=
  (prepare f.client).bind fun _ =>
    (PromiseNative.invoke f.family f.args f.body).bind fun x =>
      insist x.returned.supported ((subscribe x f.client).bind (watch x))

theorem watch_eq (x : Invocation) (q : Subscription) :
    effect (watch x q) q.world =
      (AsyncPromiseTry.attach q.world q.observed).map
        (fun t => (⟨x,q.checker,q.observed,q.world.fresh⟩,t)) := by
  rw [watch,Flow.Linear.resume,attach_eq]
  cases AsyncPromiseTry.attach q.world q.observed <;> rfl

theorem launch_eq (f : File) :
    effect (launch f) initial = f.launch.map (fun a => (a.context,a.world)) := by
  rw [launch,Flow.Linear.resume,prepare_eq,File.launch]
  dsimp only [Option.bind_eq_bind,Option.bind]
  rw [Flow.Linear.sequence,PromiseNative.invoke_eq]
  cases invoke f.before f.family f.args f.body with
  | none => rfl
  | some pair =>
    obtain ⟨x,t⟩ := pair
    dsimp only [Option.bind_eq_bind,Option.bind]
    cases x.returned.supported with
    | false => rfl
    | true =>
      rw [insist,ite_eq_left rfl,Flow.Linear.sequence,subscribe_eq]
      cases AsyncPromiseTry.subscribe t x f.client with
      | none => rfl
      | some q =>
        dsimp only [Option.bind_eq_bind,Option.bind,Option.map]
        rw [watch_eq]
        cases AsyncPromiseTry.attach q.world q.observed <;> rfl

theorem launch_iff {f : File} {w : World} {c : Context} :
    effect (launch f) initial = some (c,w) ↔ f.launch = some ⟨c,w⟩ := by
  rw [launch_eq]
  cases f.launch with
  | none => constructor <;> intro h <;> cases h
  | some entry =>
    cases entry
    constructor <;> intro h <;> cases h <;> rfl

theorem started {f : File} {w : World} {c : Context}
    (trace : Flow.VM.Trace expansion (Flow.VM.start (launch f) initial)
      (Flow.VM.start (.done c) w)) : Started f c w :=
  launch_ok (launch_iff.mp (Flow.Linear.trace_iff.mp trace))

end JsProof.Test262.AsyncPromiseTryComposition
