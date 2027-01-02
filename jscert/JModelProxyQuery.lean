import JModelProxyMethod
import FlowTypedPresenceRun
import ObjectProxyQueries

/-! Keep Get and HasProperty distinct at both the ordinary endpoint
and the trap boundary. Get passes the original receiver. Has passes
only the target and key. Both inspect the relevant post-trap state. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.ProxyTransit
open Objects (Heap ObjectId Outcome Key Descriptor)
open Objects.Proxies (Direct Trapped)
open Objects.Proxies.Forward (Endpoint Links Lookup Enabled Reaches Dispatched)
open Flow (Runs)
open Flow.Linear (machine effect sequence runs_iff effect_of_implements)
open Flow.Effect (Implements)
open Flow.ObjectEffect (next chain)
variable {S A B : Type} {h u t : Heap S} {i : ObjectId} {fuel : Nat}
variable {links : Links S} {lookup : Lookup S} {m : Select S}
open Objects.Proxies.Forward (Queries getPlain getTrap hasTrap)
open Objects.Proxies.Presence (keyValue)
open Flow.ProxyPresence (settle settle_iff)

abbrev Caller (S : Type) := ObjectId → V → List V → Code S V

def Calls (q : Queries S) (fn : Caller S) :=
  ∀ f self args, Implements machine (fn f self args) (fun h => q.trap h f self args)

def onGet (q : Queries S) (fn : Caller S) (k : Key) (r : V) : Trap S V :=
  fun f owner target => .read fun h =>
    if q.links h target = .ordinary then
      next (fn f (.object owner) [.object target,keyValue k,r]) <|
        Flow.ProxyEffect.check target (fun o v => Objects.Proxies.honorsRead v (o.own k))
    else .blocked "non-ordinary trap target"

def onHas (q : Queries S) (fn : Caller S) (k : Key) : Trap S Bool :=
  fun f owner target => .read fun h =>
    if q.links h target = .ordinary then
      next (fn f (.object owner) [.object target,keyValue k]) (settle target k)
    else .blocked "non-ordinary trap target"

variable {q : Queries S} {fn : Caller S}

theorem get_trap (ok : Calls q fn) (k r) :
    Traps (onGet q fn k r) (getTrap q k r) := by
  intro f owner target h out t
  dsimp only [onGet,getTrap]
  rw [Runs.read_iff]
  by_cases eq : q.links h target = .ordinary
  · rw [ite_eq_left eq,guard,ite_eq_left eq]
    exact chain (ok f (.object owner) [.object target,keyValue k,r])
      (fun v => Flow.ProxyEffect.check_iff target (fun o x => Objects.Proxies.honorsRead x (o.own k)) v)
  · rw [ite_eq_right eq,guard,ite_eq_right eq]
    exact Implements.blocked _

theorem has_trap (ok : Calls q fn) (k) :
    Traps (onHas q fn k) (hasTrap q k) := by
  intro f owner target h out t
  dsimp only [onHas,hasTrap]
  rw [Runs.read_iff]
  by_cases eq : q.links h target = .ordinary
  · rw [ite_eq_left eq,ite_eq_left eq]
    exact chain (ok f (.object owner) [.object target,keyValue k]) (settle_iff target k)
  · rw [ite_eq_right eq,ite_eq_right eq]
    exact Implements.blocked _

def read (q : Queries S) (m : Select S) (fn : Caller S) (k : Key)
    (r : V) (fuel i : Nat) : Code S V :=
  through q.links m (get q.accessors k r) (onGet q fn k r) fuel i

def has (q : Queries S) (m : Select S) (fn : Caller S) (k : Key)
    (fuel i : Nat) : Code S Bool :=
  through q.links m (fun id => Flow.ProxyPresence.ordinary id k) (onHas q fn k) fuel i

theorem read_iff (seen : Selects m q.readMethod) (ok : Calls q fn) (k r n i) :
    Implements machine (read q m fn k r n i)
      (fun h => Objects.Proxies.Forward.read q k r n h i) :=
  through_iff (plain := getPlain q k r) seen (get_iff q.accessors k r) (get_trap ok k r) _ _ _

theorem has_iff (seen : Selects m q.hasMethod) (ok : Calls q fn) (k n i) :
    Implements machine (has q m fn k n i)
      (fun h => Objects.Proxies.Forward.has q k n h i) :=
  through_iff (plain := fun h i => Objects.Proxies.Presence.direct h i k)
    seen (fun id => Flow.ProxyPresence.ordinary_iff id k) (has_trap ok k) _ _ _

end JsProof.JSCert.Registered.ProxyTransit
