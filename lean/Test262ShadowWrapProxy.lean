import Test262ShadowWrapCopy
import Test262ProxyRevokeRealm

/-!
Use the shared proxy machinery at both revocation points. Revocation
before copying fails at HasOwnProperty. Revocation after a successful
copy only fails when the saved target is called. The descriptor trap
receives the original target and length key before throwing.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ShadowWrap
open JsProof.Values JsProof.Objects
open GlobalVisibility (ascii varKey)
open ShadowBase (V num str)
open Objects.BoundProperties (info lengthKey nameKey)
open Objects.BoundMetadata (SetInfo setInfo lengthValue)
open Proxies.Forward
open ProxyForward (targetId handlerId innerId trapId)
open Proxies.Forward.Revocation (revoke)

namespace Proxy

abbrev Store := Revocation.Store
def base := ProxyRevoke.fresh
def outer := base.nodes.length
def start := (base.allocate {}).2

def methodKey : Proxies.Method → Key
  | .own => varKey "getOwnPropertyDescriptor"
  | .read => varKey "get"
  | _ => varKey "unused"

def lookup (h : Store) (i : ObjectId) (m : Proxies.Method) :=
  (ProxyForward.lookup (S:=Revocation.State)
    (match m with | .own => "getOwnPropertyDescriptor" | .read => "get" | _ => "unused")
    h i).getD (.typeError,h)

def deny (h : Store) (fn owner target : ObjectId) (k : Key) : Outcome Revocation.State Proxies.Report :=
  if fn = trapId ∧ owner = handlerId ∧ target = targetId ∧ k = lengthKey then
    let (e,t) := h.allocate {prototype := some 0}
    (.throwValue (.object e),t)
  else (.typeError,h)

def hooks : Proxies.Hooks Revocation.State :=
  {Proxies.inert with link := Revocation.links innerId,lookup := lookup,own := deny}

def cross := wrap hooks ProxyForward.inert outer innerId

def late := ((cross start).getD (.typeError,start)).2
def wrapperId := start.nodes.length
def dead := (revoke start).2
def hidden := (dead.allocate (shell outer)).2

theorem lifecycle :
    start.extra = Revocation.created innerId targetId handlerId ∧
    cross start = some (.normal wrapperId,late) ∧
    late.extra = start.extra ∧
    (∃ o, late.node wrapperId = some o ∧ o.prototype = some outer ∧
      o.own lengthKey = some (info (num 0)) ∧ o.own nameKey = some (info (str ""))) :=
  ⟨rfl,rfl,rfl,_,rfl,rfl,rfl,rfl⟩

theorem before :
    revoke start = (.normal .undef,dead) ∧
    Proxies.own hooks hidden innerId lengthKey = some (.typeError,hidden) ∧
    cross dead = some (.typeError,hidden) :=
  ⟨rfl,rfl,failed_own rfl⟩

theorem after (self : V) (args : List V) (n : Nat) :
    revoke late = (.normal .undef,(revoke late).2) ∧
    Proxies.Forward.call ProxyRevoke.machine (n+1) (revoke late).2 innerId self args =
      some (.typeError,(revoke late).2) :=
  ⟨rfl,Revocation.after_revocation (target:=targetId) (handler:=handlerId)
      rfl rfl self args n⟩

def trapName := "getOwnPropertyDescriptor"
def installed := start.setNode handlerId (ProxyForward.handler (.trap trapName))
def phase := (installed.allocate (shell outer)).2
def raised := phase.allocate {prototype := some 0}

theorem descriptor_trap :
    lookup phase handlerId .own = (.normal (some trapId),phase) ∧
    deny phase trapId handlerId targetId lengthKey = (.throwValue (.object raised.1),raised.2) ∧
    Proxies.own hooks phase innerId lengthKey = some (.throwValue (.object raised.1),raised.2) ∧
    cross installed = some (.typeError,raised.2) := by
  have hit : Proxies.own hooks phase innerId lengthKey =
      some (.throwValue (.object raised.1),raised.2) := rfl
  exact ⟨rfl,rfl,hit,thrown_length (.thrown hit)⟩

end Proxy

end JsProof.Test262.ShadowWrap
