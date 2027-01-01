import FlowPromiseNativeTry
import Test262AsyncPromiseTryLaunch

/-!
The protected throwsAsync client allocates an extra promise to capture
the original outcome. It attaches the checker before the outer promise
adopts that checker's result. The two stages use different capabilities.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncPromiseTryComposition
open AsyncPromiseTry
open PromiseMethod (World Pair Job)
open PromiseMethodComposition (Small)
open Flow.Linear (effect machine expansion fetch insist store)

def attach (id : Nat) : Small Unit :=
  PromiseNative.grant.bind fun cap =>
    PromiseNative.listen id cap.dest (.reaction cap (.thenPair .absent .absent))

def relay (id : Nat) : Small Unit :=
  PromiseNative.grant.bind fun target =>
    PromiseNative.grant.bind fun child =>
      PromiseNative.listen id child.dest (.forward target child)

theorem attach_eq (id : Nat) (s : World) :
    store (attach id) s = AsyncPromiseTry.attach s id := by
  exact PromiseNative.listen_eq _ _ _ s.allocate

theorem relay_eq (id : Nat) (s : World) :
    store (relay id) s = AsyncPromiseTry.relay s id := by
  exact PromiseNative.listen_eq _ _ _ s.allocate.allocate

def checker (id : Nat) : Small Subscription :=
  .read fun s => (attach id).bind fun _ => .read fun t =>
    .done ⟨some s.fresh,s.fresh.dest,t⟩

def protect (id : Nat) : Small Subscription :=
  .read fun s => (relay id).bind fun _ => .read fun u =>
    (attach s.fresh.dest).bind fun _ =>
      (PromiseNative.attempt initial.fresh (.fulfilled (.promise u.fresh.dest))).bind fun _ =>
        .read fun w => .done ⟨some u.fresh,initial.fresh.dest,w⟩

def subscribe (x : Invocation) : Client → Small Subscription
  | .direct => .read fun s => .done ⟨none,x.cap.dest,s⟩
  | .same _ => checker x.cap.dest
  | .caught expected _ =>
    .read fun s => insist (x.family.instanceOf expected) <|
      .write (s.check true) (checker x.cap.dest)
  | .throws => protect x.cap.dest

theorem checker_eq (id : Nat) (s : World) :
    effect (checker id) s =
      (AsyncPromiseTry.attach s id).map (fun t => (⟨some s.fresh,s.fresh.dest,t⟩,t)) := by
  rw [checker,effect,Flow.Linear.resume,attach_eq]
  cases AsyncPromiseTry.attach s id <;> rfl

theorem protect_eq (x : Invocation) (s : World) :
    effect (protect x.cap.dest) s =
      (AsyncPromiseTry.subscribe s x .throws).map (fun q => (q,q.world)) := by
  rw [protect,effect,Flow.Linear.resume,relay_eq,AsyncPromiseTry.subscribe]
  cases AsyncPromiseTry.relay s x.cap.dest with
  | none => rfl
  | some u =>
    dsimp only [Option.bind_eq_bind,Option.bind]
    rw [effect,Flow.Linear.resume,attach_eq]
    cases AsyncPromiseTry.attach u s.fresh.dest with
    | none => rfl
    | some v =>
      dsimp only [Option.bind_eq_bind,Option.bind]
      rw [Flow.Linear.resume,PromiseNative.attempt_eq]
      cases v.attempt initial.fresh (.fulfilled (.promise u.fresh.dest)) <;> rfl

theorem subscribe_eq (x : Invocation) (c : Client) (s : World) :
    effect (subscribe x c) s =
      (AsyncPromiseTry.subscribe s x c).map (fun q => (q,q.world)) := by
  cases c with
  | direct => rfl
  | same v =>
    rw [subscribe,checker_eq,AsyncPromiseTry.subscribe]
    cases AsyncPromiseTry.attach s x.cap.dest <;> rfl
  | caught expected v =>
    rw [subscribe,effect,AsyncPromiseTry.subscribe]
    cases x.family.instanceOf expected with
    | false => rfl
    | true =>
      rw [insist,ite_eq_left rfl,effect,checker_eq]
      dsimp only [guard,ite_eq_left rfl,Option.bind_eq_bind,Option.bind]
      cases AsyncPromiseTry.attach (s.check true) x.cap.dest <;> rfl
  | throws => exact protect_eq x s

end JsProof.Test262.AsyncPromiseTryComposition
