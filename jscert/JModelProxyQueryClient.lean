import JModelProxyQueryMethod

/-! Select the concrete callback, receiver and starting object independently.
Normal executions of either query preserve the particular view's heap. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.QueryView
open Objects (Heap ObjectId Outcome Key)
open Objects.Proxies.Presence (keyValue)
open Flow (Runs)
open Flow.Linear (machine effect sequence runs_iff)
open Test262.ProxyForward (trapId handlerId targetId)
open Test262.ProxyQuery (Section Program Query Origin Memory Trap View Wanted realm view original)
open Test262.GeneratorMeta (num flag)
open ProxyTransit (V Code Fixed named)
variable {s : Section} {v : View} {h t : Memory} {k : Key} {a : V}
open Test262.ProxyQuery (Reads Has)
open ProxyTransit (named_fixed Selects Calls)

structure Client (s : Section) (v : View) : Prop where
  get : Selects (named "get") v.queries.readMethod
  has : Selects (named "has") v.queries.hasMethod
  calls : Calls v.queries (dispatch s)
  inert : ProxyTransit.Inert v.queries.accessors

theorem actual (s : Section) : Client s (original s) := by
  refine ⟨ProxyTransit.names _,ProxyTransit.names _,?_,getter _⟩
  intro id self args h answer t
  rw [runs_iff,callback_effect]
  rfl

theorem origin (s : Section) (o : Origin) : Client s (view s o) := by
  have c := actual s
  cases o <;> exact ⟨c.get,c.has,c.calls,c.inert⟩

def get (s : Section) (v : View) (k : Key) :=
  ProxyTransit.read v.queries (named "get") (dispatch s) k v.self 3 v.base

def has (s : Section) (v : View) (k : Key) :=
  ProxyTransit.has v.queries (named "has") (dispatch s) k 3 v.base

theorem get_kept (ok : Client s v) (k) : Fixed (get s v k) :=
  ProxyTransit.read_fixed (named_fixed _) ok.inert (static_call s) k _ _ _

theorem has_kept (s : Section) (v : View) (k) : Fixed (has s v k) := by
  intro a b c run
  exact ProxyTransit.has_fixed (q:=v.queries) (named_fixed "has") (static_call s) k 3 v.base run

theorem reads (ok : Client s v) (k) (wanted : Wanted) :
    Runs machine (get s v k) v.h (.normal (wanted.value v)) v.h ↔ Reads v k wanted := by
  constructor
  · intro run
    exact ⟨v.h,Objects.Proxies.Forward.through_iff.mp
      ((ProxyTransit.read_iff ok.get ok.calls k v.self 3 v.base).mp run)⟩
  · rintro ⟨t,hit⟩
    have run := (ProxyTransit.read_iff ok.get ok.calls k v.self 3 v.base).mpr
      (Objects.Proxies.Forward.through_iff.mpr hit)
    cases get_kept ok k run
    exact run

theorem present (ok : Client s v) (k expected) :
    Runs machine (has s v k) v.h (.normal expected) v.h ↔ Has v k expected := by
  constructor
  · intro run
    exact ⟨v.h,Objects.Proxies.Forward.through_iff.mp
      ((ProxyTransit.has_iff ok.has ok.calls k 3 v.base).mp run)⟩
  · rintro ⟨t,hit⟩
    have run := (ProxyTransit.has_iff ok.has ok.calls k 3 v.base).mpr
      (Objects.Proxies.Forward.through_iff.mpr hit)
    cases has_kept s v k run
    exact run

end JsProof.JSCert.Registered.QueryView
