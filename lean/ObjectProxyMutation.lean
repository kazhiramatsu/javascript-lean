import ObjectProxyForwardRun
import ObjectProxyReflectWrite
import ObjectProxyDelete

/-!
ECMA-262 §§10.5.5–6 and 10.5.10 for any chain of forwarding proxies.
Active traps in this fragment have ordinary targets. An own trap
produces a complete descriptor or undefined with no observable
ToPropertyDescriptor work. A define trap receives the fields present
in the operation, including absence of individual attributes.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Proxies.Forward
open Values

variable {S : Type}

namespace Mutations
open Properties (Fields)

structure API (S : Type) where
  links : Links S
  select : Method → Lookup S
  erase : Lookup S
  accessors : Calls S
  call : Heap S → ObjectId → Value → List Value → Option (Outcome S Value)
  report : Heap S → ObjectId → ObjectId → ObjectId → Key → Option (Outcome S (Option Descriptor))
  edit : Heap S → ObjectId → ObjectId → ObjectId → Key → Fields → Option (Outcome S Bool)
  direct : Heap S → ObjectId → Key → Fields → Option (Outcome S Bool)

def ownTrap (api : API S) (k : Key) : Trapped S (Option Descriptor) := fun h f owner target => do
  guard (api.links h target = .ordinary)
  validate target (← api.report h f owner target k) (fun o d => honorsOwn o k d)

def own (api : API S) (fuel : Nat) (k : Key) : Direct S (Option Descriptor) :=
  through api.links (api.select .own) (fun h i => Integrity.ordinary.own h i k) (ownTrap api k) fuel

def defineTrap (api : API S) (k : Key) (d : Fields) : Trapped S Bool := fun h f owner target => do
  guard (api.links h target = .ordinary)
  Integrity.Proxy.finishDefine target k d (← api.edit h f owner target k d)

def define (api : API S) (fuel : Nat) (k : Key) (d : Fields) : Direct S Bool :=
  through api.links (api.select .define) (fun h i => api.direct h i k d) (defineTrap api k d) fuel

def removeTrap (api : API S) (k : Key) : Trapped S Bool := fun h f owner target =>
  if api.links h target = .ordinary then
    Removal.choose ⟨api.links,api.erase,api.call⟩ target owner k (some f) h
  else none

def remove (api : API S) (fuel : Nat) (k : Key) : Direct S Bool :=
  through api.links api.erase (fun h i => Deletion.remove h i k) (removeTrap api k) fuel

variable {api : API S} {h t : Heap S} {i target owner f : ObjectId}
  {k : Key} {v : Value} {n : Nat} {d : Fields} {out : Outcome S Bool}

theorem own_forwards (live : api.links h i = .live target owner)
    (miss : api.select .own h owner = some (.normal none,t)) :
    own api (n+1) k h i = own api n k t target := only_target live miss

theorem define_forwards (live : api.links h i = .live target owner)
    (miss : api.select .define h owner = some (.normal none,t)) :
    define api (n+1) k d h i = define api n k d t target := only_target live miss

theorem remove_forwards (live : api.links h i = .live target owner)
    (miss : api.erase h owner = some (.normal none,t)) :
    remove api (n+1) k h i = remove api n k t target := only_target live miss

theorem removed_iff (plain : api.links h i = .ordinary) :
    remove api (n+1) k h i = some out ↔ Deletion.Removed h i k out := by
  rw [remove,only_ordinary plain]
  exact Deletion.remove_iff

theorem selected_delete (live : api.links h i = .live target owner)
    (found : api.erase h owner = some (.normal (some f),t))
    (plain : api.links t target = .ordinary) :
    remove api (n+1) k h i = some out ↔
      Removal.Chosen ⟨api.links,api.erase,api.call⟩ target owner k (some f) t out := by
  rw [remove,only_trap live found,removeTrap,ite_eq_left plain]
  exact Removal.choose_iff


end Mutations

end JsProof.Objects.Proxies.Forward
