import ObjectSuppressed
import ObjectProxyDispatch

/-! ECMA-262 draft §20.5.8.1.1. Unlike a stack constructor, a
SuppressedError call without new uses the active function as newTarget.
The caller supplies a constructor, an accessible realm for fallback
and a live or revoked Proxy projection for the prototype read. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.Suppressed
open Resources (Slots State)
open ConstructorRealm (choose Chosen protoKey Default)
open Outcome (after Follows)
variable {S : Type}

structure Ops (S : Type) where
  original : ObjectId
  proxies : Proxies.Hooks (Slots S)
  target : ConstructorRealm.Ops (Slots S)
  fallback : Default
  strings : Strings.Ops (Slots S)

def prototype (ops : Ops S) (f : ObjectId) (h : State S) :=
  after (Proxies.get ops.proxies ops.target.calls h f protoKey (.object f))
    (choose ops.target f ops.fallback)

def Selected (ops : Ops S) (f : ObjectId) (h : State S) :=
  Outcome.Then (Proxies.get ops.proxies ops.target.calls h f protoKey (.object f))
    (Chosen ops.target f ops.fallback)

theorem selected {ops : Ops S} {f h r} :
    prototype ops f h = some r ↔ Selected ops f h r :=
  Outcome.then_iff (fun _ _ => ConstructorRealm.choose_iff)

def construct (ops : Ops S) (target : Option ObjectId) (a : Args) (h : State S) :=
  after (prototype ops (target.getD ops.original) h) (fun p => populate ops.strings p a)

def Constructed (ops : Ops S) (target : Option ObjectId) (a : Args) (h : State S) :=
  Follows (Selected ops (target.getD ops.original) h)
    (fun p => Initialized ops.strings p a)

theorem construct_iff {ops : Ops S} {target a h r} :
    construct ops target a h = some r ↔ Constructed ops target a h r :=
  Outcome.after_iff (fun _ => selected) (fun _ _ => populate_iff)

theorem default_target (ops : Ops S) (a : Args) (h : State S) :
    construct ops none a h = construct ops (some ops.original) a h := rfl

theorem abrupt {ops : Ops S} {target : Option ObjectId} {h e t}
    (hit : Proxies.get ops.proxies ops.target.calls h (target.getD ops.original)
      protoKey (.object (target.getD ops.original)) = some (.throwValue e,t)) (a : Args) :
    construct ops target a h = some (.throwValue e,t) :=
  construct_iff.mpr (.thrown (.thrown hit))

theorem object {ops : Ops S} {f h p t}
    (hit : Proxies.get ops.proxies ops.target.calls h f protoKey (.object f) =
      some (.normal (.object p),t)) (a : Args) :
    construct ops (some f) a h = populate ops.strings p a t := by
  change after (prototype ops f h) _ = _
  rw [show prototype ops f h = some (.normal p,t) from selected.mpr (.normal hit .object)]
  rfl

theorem fallback {ops : Ops S} {f h v t r}
    (hit : Proxies.get ops.proxies ops.target.calls h f protoKey (.object f) =
      some (.normal v,t)) (nonobj : ∀ i, v ≠ .object i)
    (found : ops.target.realm f = some r) (a : Args) :
    construct ops (some f) a h = populate ops.strings (ops.fallback r) a t := by
  change after (prototype ops f h) _ = _
  rw [show prototype ops f h = some (.normal (ops.fallback r),t) from
    selected.mpr (.normal hit (.other nonobj found))]
  rfl

end JsProof.Objects.Suppressed
