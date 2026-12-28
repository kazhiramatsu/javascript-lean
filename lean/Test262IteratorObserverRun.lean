import Test262IteratorObserverProxy

/-!
The invalid-this branch extracts a real prototype and invokes the
method twice with fresh, distinct unbranded receivers. Neither path
can mutate the observer log. Successful paths check both snapshots
on the same heap, with an independent test of object identity.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorObserver
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (Reader take text datum)
open IteratorPlan (staticRead iterProto iterCtor)
open IteratorTrace (Memory Response Cell data root stuck)
open Iteration.From (Handle)
open Assignment.Closing (Hooks returnKey)
open IteratorStream (completed complete_ok)
open IteratorShape (fromId)
open IteratorFrom (ObjectResult initial cfg returnFn func)

def acquire (c : Context) (h : Memory) : Option (Handle × Memory) := do
  guard (decide (staticRead h iterCtor (key "from") = some (.object fromId)))
  let out ← Iteration.Observed.acquire (proxy c) (ops c) cfg h c.proxy
  guard (decide (staticRead out.2 iterCtor (key "prototype") = some (.object iterProto)))
  guard (!(data out.2).invalid)
  return out

theorem acquired {c h w t} (ok : acquire c h = some (w,t)) :
    Get (ops c).call h iterCtor (key "from") (.object iterCtor) h.nodes.length
      (.normal (.object fromId),h) ∧
    Iteration.Observed.Acquired (proxy c) (ops c) cfg h c.proxy w t ∧
    Get (ops c).call t iterCtor (key "prototype") (.object iterCtor) t.nodes.length
      (.normal (.object iterProto),t) := by
  obtain ⟨_,fn,rest⟩ := unpack ok
  obtain ⟨out,hit,rest⟩ := unpack rest
  obtain ⟨_,proto,rest⟩ := unpack rest
  obtain ⟨_,_,eq⟩ := unpack rest
  cases eq
  exact ⟨IteratorPlan.static_get (of_decide_eq_true (guarded fn)) _,
    Iteration.Observed.acquired hit,IteratorPlan.static_get (of_decide_eq_true (guarded proto)) _⟩

def leave (c : Context) (h : Memory) (w : Handle) : Option (V × Memory) := do
  guard (decide (staticRead h w.id returnKey = some (.object returnFn)))
  let (.normal v,t) ← Iteration.Observed.leave (proxy c) (ops c) root h w.slot | none
  guard (!(data t).invalid)
  return (v,t)

theorem left {c h w t v} (ok : leave c h w = some (v,t)) :
    ∃ r got, w.slot = some r ∧
      Proxies.get (proxy c) (ops c).call h r.iterator returnKey (.object r.iterator) = some got ∧
      Iteration.From.afterReturn (ops c) root r.iterator got = (.normal v,t) ∧
      (data t).invalid = false := by
  obtain ⟨_,_,rest⟩ := unpack ok
  obtain ⟨⟨exit,u⟩,hit,rest⟩ := unpack rest
  cases exit with
  | normal result =>
    obtain ⟨_,safe,eq⟩ := unpack rest
    cases eq
    cases slot : w.slot with
    | none => rw [slot] at hit;cases hit
    | some r =>
      rw [slot] at hit
      obtain ⟨got,read,eq⟩ := Iteration.Observed.leave_iff.mp hit
      exact ⟨_,_,rfl,read,eq,IteratorTrace.false_of_guard safe⟩
  | _ => cases rest

abbrev Matches (c : Context) (h : Memory) (xs : List Datum) : Prop :=
  IteratorStream.readArray h c.log = some (xs.map Value.primitive)

def Equal (c : Context) (same : Bool) (v : V) : Prop :=
  (same = true → c.expected.map Value.object = some v)

def observe (c : Context) (h : Memory) (a b : List Datum) (same : Bool) : Option Memory := do
  let (w,t) ← acquire c h
  guard (decide (IteratorStream.readArray t c.log = some (a.map Value.primitive)))
  let (v,z) ← leave c t w
  guard (!same || decide (c.expected.map Value.object = some v))
  guard (decide (IteratorStream.readArray z c.log = some (b.map Value.primitive)))
  return z

theorem observed {c h a b same z} (ok : observe c h a b same = some z) :
    ∃ w t v m got,
      Iteration.Observed.Acquired (proxy c) (ops c) cfg h c.proxy w t ∧ Matches c t a ∧
      w.slot = some ⟨c.proxy,m⟩ ∧
      Proxies.get (proxy c) (ops c).call t c.proxy returnKey (.object c.proxy) = some got ∧
      Iteration.From.afterReturn (ops c) root c.proxy got = (.normal v,z) ∧
      Equal c same v ∧ Matches c z b := by
  obtain ⟨⟨w,t⟩,conversion,rest⟩ := unpack ok
  obtain ⟨_,before,rest⟩ := unpack rest
  obtain ⟨⟨v,u⟩,called,rest⟩ := unpack rest
  obtain ⟨_,id,rest⟩ := unpack rest
  obtain ⟨_,after,eq⟩ := unpack rest
  cases eq
  have captured := (acquired conversion).2.1
  obtain ⟨_,method,_,_,slot⟩ := Iteration.Observed.retained captured
  obtain ⟨r,got,cell,read,value,_⟩ := left called
  cases Option.some.inj (slot.symm.trans cell)
  refine ⟨w,t,v,method,got,captured,of_decide_eq_true (guarded before),slot,read,value,?_,
    of_decide_eq_true (guarded after)⟩
  intro yes
  subst same
  exact of_decide_eq_true (guarded id)

structure Borrowed where
  owner : Handle
  prototype : ObjectId

def borrow : Option (Borrowed × Memory) := do
  let (id,h) := initial.allocate {prototype := some root}
  let (w,t) ← IteratorFrom.make {} h (.object id)
  let o ← t.node w.id
  let p ← o.prototype
  return (⟨w,p⟩,t)

def bad (w : Borrowed) (h : Memory) (self : ObjectId) : Option Memory := do
  guard (decide (staticRead h w.prototype returnKey = some (.object returnFn)))
  guard (decide (self ≠ w.owner.id))
  let (.typeError,t) ← Iteration.Observed.leave Proxies.inert (IteratorFrom.hooks {}) root h
    (IteratorFrom.slot w.owner (.object self)) | none
  return t

theorem unchanged {w h self t} (ok : bad w h self = some t) :
    self ≠ w.owner.id ∧ t = h ∧
    ∀ px ops, Iteration.Observed.leave px ops root h
      (IteratorFrom.slot w.owner (.object self)) = some (.typeError,h) := by
  obtain ⟨_,_,rest⟩ := unpack ok
  obtain ⟨_,different,rest⟩ := unpack rest
  have ne := of_decide_eq_true (guarded different)
  have ne' : Value.object self ≠ .object w.owner.id := fun eq => ne (Value.object.inj eq)
  rw [IteratorFrom.slot,ite_eq_right ne'] at rest ⊢
  cases rest
  exact ⟨ne,rfl,fun _ _ => rfl⟩

def invalidRun (s : Setup) (xs : List Datum) : Option Memory := do
  let (w,h) ← borrow
  let (id,t) := h.allocate {prototype := some root}
  let k ← bad w t id
  let (c,u) ← create k s true
  let z ← bad w u c.proxy
  guard (decide (IteratorStream.readArray z c.log = some (xs.map Value.primitive)))
  return z

theorem invalid_untouched {s xs z} (ok : invalidRun s xs = some z) :
    ∃ w h c, borrow = some (w,h) ∧ create (h.allocate {prototype := some root}).2 s true = some (c,z) ∧
      c.proxy ≠ w.owner.id ∧ Matches c z xs ∧
      Iteration.Observed.leave (proxy c) (ops c) root z (IteratorFrom.slot w.owner (.object c.proxy)) =
        some (.typeError,z) := by
  obtain ⟨⟨w,h⟩,got,rest⟩ := unpack ok
  obtain ⟨k,first,rest⟩ := unpack rest
  obtain ⟨⟨c,u⟩,ready,rest⟩ := unpack rest
  obtain ⟨t,second,rest⟩ := unpack rest
  obtain ⟨_,read,eq⟩ := unpack rest
  cases eq
  rw [(unchanged first).2.1, ← (unchanged second).2.1] at ready
  have path := (unchanged second).2.2 (proxy c) (ops c)
  rw [← (unchanged second).2.1] at path
  exact ⟨w,h,c,got,ready,(unchanged second).1,of_decide_eq_true (guarded read),path⟩
end JsProof.Test262.IteratorObserver
