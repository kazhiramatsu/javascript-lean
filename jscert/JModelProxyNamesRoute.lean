import JModelProxyNamesValues

/-! Call ownKeys with the handler as this and target as sole argument.
Read the returned array-like before re-checking the target invariants.
The checked list retains the order of the returned keys. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.ProxyListing
open Objects (Heap ObjectId Key Outcome Descriptor)
open Objects.Assign (indexKey lengthKey)
open Objects.Proxies (honorsKeys)
open Objects.Proxies.Presence (keyValue)
open Objects.Proxies.Forward.Names (API)
open Flow (Runs)
open Flow.Linear (machine effect runs_iff sequence effect_of_implements)
open Flow.Effect (Implements)
open Flow.ObjectEffect (next chain lift atomic)
open ProxyTransit (V Code named)
open ProxyCommit (Stage stage EndpointAt)
variable {S : Type} {h u t : Heap S} {k : Key} {ks xs ys : List Key}
  {id target owner f : ObjectId} {api : API S}
open ProxyTransit (Traps Select Selects through through_iff)
open Objects.Proxies.Forward.Names (finish)

def result (api : API S) (target : ObjectId) : V → Code S (List Key)
  | .object i => next (read api.read api.budget i) (Flow.ProxyEffect.check target honorsKeys)
  | _ => .done .typeError

theorem result_iff (api : API S) (target v) :
    Implements machine (result api target v) (finish api target v) := by
  cases v with
  | object i =>
    exact chain (read_iff api.read api.budget i) (Flow.ProxyEffect.check_iff target honorsKeys)
  | _ => exact Implements.done _

def trap (api : API S) : ProxyTransit.Trap S (List Key) :=
  fun f owner target => .read fun h =>
    if api.links h target = .ordinary then
      next (lift (fun h => api.call h f (.object owner) [.object target])) (result api target)
    else .blocked "non-ordinary trap target"

theorem trap_iff (api : API S) :
    Traps (trap api) (Objects.Proxies.Forward.Names.trap api) := by
  intro f owner target h out t
  dsimp only [trap,Objects.Proxies.Forward.Names.trap]
  rw [Runs.read_iff]
  by_cases yes : api.links h target = .ordinary
  · rw [ite_eq_left yes,ite_eq_left yes]
    exact chain (atomic (fun h => api.call h f (.object owner) [.object target]))
      (result_iff api target)
  · rw [ite_eq_right yes,ite_eq_right yes]
    exact Implements.blocked _

def direct : ProxyTransit.Base S (List Key) :=
  fun i => lift (fun h => Objects.Integrity.ordinary.keys h i)

def run (api : API S) (m : Select S) (fuel : Nat) :=
  through api.links m direct (trap api) fuel

theorem run_iff {m : Select S} (ok : Selects m api.lookup) (fuel i) :
    Implements machine (run api m fuel i)
      (fun h => Objects.Proxies.Forward.Names.run api fuel h i) :=
  through_iff (plain:=Objects.Integrity.ordinary.keys) ok (fun _ => atomic _) (trap_iff api) _ _ _

theorem listed {m : Select S} (ok : Selects m api.lookup) {fuel} :
    EndpointAt api.links api.lookup m direct (trap api) fuel id h ks t ↔
      Objects.Proxies.Forward.Names.Listed api fuel h id (.normal ks,t) :=
  (ProxyCommit.endpoint ok).trans ((run_iff ok fuel id).trans Objects.Proxies.Forward.Names.run_iff)

end JsProof.JSCert.Registered.ProxyListing
