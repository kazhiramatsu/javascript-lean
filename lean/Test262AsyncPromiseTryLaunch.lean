import Test262AsyncPromiseTryObserve

/-!
The first asyncHelpers promise is created before entering the protected function. In all four forms the callback has finished, including any abrupt exit, before a reaction is attached to the Promise.try result.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncPromiseTry
open PromiseMethod (World Pair Segment)
open Async (Outcome bind_some)

def File.before (f : File) : World :=
  match f.client with
  | .throws => initial.allocate
  | _ => initial

theorem File.before_segment (f : File) : Segment initial f.before := by
  unfold before
  cases f.client <;> first | exact .refl _ | exact .allocate _

def attach (s : World) (source : Nat) : Option World :=
  s.allocate.listen source s.fresh.dest (.reaction s.fresh (.thenPair .absent .absent))

theorem attach_segment {s t : World} {id : Nat} (step : attach s id = some t) :
    Segment s t := (Segment.allocate _).trans (Segment.listen step)

-- The pinned helper first captures resolve/reject for resSettlementP.
-- Both callbacks return undefined, allocating an ignored child. After the
-- constructor check is subscribed, the outer capability adopts its result.
def relay (s : World) (id : Nat) : Option World :=
  s.allocate.allocate.listen id s.allocate.fresh.dest (.forward s.fresh s.allocate.fresh)

theorem relay_segment {s t : World} {id : Nat} (ok : relay s id = some t) : Segment s t :=
  ((Segment.allocate s).trans (Segment.allocate _)).trans (Segment.listen ok)

structure Subscription where
  checker : Option Pair
  observed : Nat
  world : World

def subscribe (s : World) (x : Invocation) : Client → Option Subscription
  | .direct => some ⟨none,x.cap.dest,s⟩
  | .same _ => do return ⟨some s.fresh,s.fresh.dest,← attach s x.cap.dest⟩
  | .caught expected _ => do
    guard (x.family.instanceOf expected)
    let t := s.check true
    return ⟨some t.fresh,t.fresh.dest,← attach t x.cap.dest⟩
  | .throws => do
    let u ← relay s x.cap.dest
    let v ← attach u s.fresh.dest
    let w ← v.attempt initial.fresh (.fulfilled (.promise u.fresh.dest))
    return ⟨some u.fresh,initial.fresh.dest,w⟩

theorem throws_setup {s : World} {x : Invocation} {q : Subscription}
    (h : subscribe s x .throws = some q) :
    ∃ u v, relay s x.cap.dest = some u ∧ attach u s.fresh.dest = some v ∧
      v.attempt initial.fresh (.fulfilled (.promise u.fresh.dest)) = some q.world ∧
      q.checker = some u.fresh ∧ q.observed = initial.fresh.dest := by
  rw [subscribe] at h
  obtain ⟨u,relay,h⟩ := bind_some h
  obtain ⟨v,check,h⟩ := bind_some h
  obtain ⟨_,adopt,h⟩ := bind_some h
  cases h
  exact ⟨u,v,relay,check,adopt,rfl,rfl⟩

theorem subscribe_segment {s : World} {x : Invocation} {c : Client} {q : Subscription}
    (ok : subscribe s x c = some q) : Segment s q.world := by
  cases c with
  | direct => cases ok; exact .refl _
  | same =>
    rw [subscribe] at ok
    obtain ⟨_,step,ok⟩ := bind_some ok
    cases ok
    exact attach_segment step
  | caught =>
    rw [subscribe] at ok
    obtain ⟨_,ok⟩ := AsyncPromiseIter.guardSome ok
    obtain ⟨_,step,ok⟩ := bind_some ok
    cases ok
    exact (Segment.check _ true).trans (attach_segment step)
  | throws =>
    obtain ⟨_,_,relay,hook,adopt,_⟩ := throws_setup ok
    exact ((relay_segment relay).trans (attach_segment hook)).trans (Segment.attempt adopt)

def File.launch (f : File) : Option Snapshot := do
  let (x,t) ← invoke f.before f.family f.args f.body
  guard x.returned.supported
  let q ← subscribe t x f.client
  let w ← attach q.world q.observed
  return ⟨⟨x,q.checker,q.observed,q.world.fresh⟩,w⟩

structure Started (f : File) (c : Context) (s : World) : Prop where
  effects : Segment initial s
  synchronous : ∃ t q,
    Performed f.before f.family f.args f.body c.invocation t ∧
    t.tasks.lookup c.invocation.cap.dest = some (.settled c.invocation.returned) ∧
    t.tasks.queue = [] ∧ t.host = (call f.before.allocate f.args f.body).2.host ∧
    subscribe t c.invocation f.client = some q ∧
    c.checked = q.checker ∧ c.observed = q.observed ∧ c.notice = q.world.fresh ∧
    attach q.world q.observed = some s

theorem launch_ok {f : File} {c : Context} {s : World}
    (ok : f.launch = some ⟨c,s⟩) : Started f c s := by
  unfold File.launch at ok
  obtain ⟨⟨x,t⟩,invoked,ok⟩ := bind_some ok
  obtain ⟨supported,ok⟩ := AsyncPromiseIter.guardSome ok
  obtain ⟨q,sub,ok⟩ := bind_some ok
  obtain ⟨_,notice,ok⟩ := bind_some ok
  cases ok
  have ran := invoke_iff.mp invoked
  have fresh : f.before.claimed.contains f.before.nextPair = false := by
    unfold File.before
    cases f.client <;> rfl
  have clean : f.before.methods = [] := by unfold File.before; cases f.client <;> rfl
  have idle : f.before.tasks.queue = [] := by unfold File.before; cases f.client <;> rfl
  obtain ⟨done,empty,effects⟩ := ran.immediate fresh clean supported
  exact ⟨((f.before_segment.trans ran.segment).trans (subscribe_segment sub)).trans
    (attach_segment notice),t,q,ran,done,empty.trans idle,effects,sub,rfl,rfl,rfl,notice⟩

end JsProof.Test262.AsyncPromiseTry
