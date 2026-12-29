import Test262StackProxyTraps

/-!
The proxy and Error.prototype are different identities. Passing the former logs the complete own descriptor then invokes the set trap, which acknowledges without mutating the target. Passing the latter rejects before either trap.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StackProxy
open JsProof.Values JsProof.Objects
open GlobalVisibility (ascii varKey)
open ErrorRender (text)
open StackAccess (V key home start)
open JsProof.Objects.Proxies (Method Link)
open JsProof.Objects.Properties (Fields Field)

open JsProof.Objects.Proxies.Forward (ordinaryLookup)
open JsProof.Objects.Proxies.Forward.Mutations (API)

open JsProof.Objects.Proxies.Forward.Mutations (own define write)

def outer := begin base home .acknowledge .write
def wrap := enter base outer
def seen := record wrap (.own outer.owner key)
def after := push seen (IntrinsicOwn.materialize 0 StackAccess.Realm.local_.desc)
def done (s : Text) := record after (.write outer.owner key (text s))

theorem reported : own (ops outer) 2 key wrap outer.proxy =
    some (.normal (some StackAccess.Realm.local_.desc),after) := rfl

theorem accepted (v : Text) : write (ops outer) 2 2 outer.proxy key (text v) after outer.proxy =
    some (.normal true,done v) := rfl

def homeObject := StackAccess.Realm.local_.prototype
def homeSlot := StackAccess.Realm.local_.desc

structure Wrapped (s : Text) : Prop where
  target : outer.target = home ∧ outer.proxy ≠ home
  starts : wrap.node home = some homeObject ∧ homeObject.own key = some homeSlot
  request : own (ops outer) 2 key wrap outer.proxy = some (.normal (some homeSlot),after)
  setter : write (ops outer) 2 2 outer.proxy key (text s) after outer.proxy =
    some (.normal true,done s)
  returned : invoke outer wrap s = some (.normal .undef,done s)
  events : (done s).extra = [.own outer.owner key,.write outer.owner key (text s)]
  unchanged : (done s).node home = wrap.node home

theorem wrapped (s : Text) : Wrapped s :=
  ⟨⟨rfl,by decide⟩,⟨rfl,rfl⟩,reported,accepted s,
    throughSet _ (by decide) _ s reported (accepted s),rfl,rfl⟩

theorem direct (s : Text) :
    P.apply (ops outer) 2 wrap (.object home) (text s) = some (.typeError,wrap) ∧
    wrap.extra = [] := ⟨P.no_home_dispatch _ _ _ _,rfl⟩

end JsProof.Test262.StackProxy
