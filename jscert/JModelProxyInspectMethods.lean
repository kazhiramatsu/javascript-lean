import JModelProxyMutationEffects
import JModelProxyPlain
import Test262ProxyInspectCheck

/-! An active descriptor trap or definition is allowed. The ordinary
get and ownKeys clients instead require complete forwarding. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.InspectTarget
open Objects (Heap ObjectId Key Outcome Descriptor)
open Objects.Properties (Fields)
open Flow (Runs)
open Flow.Linear (machine effect runs_iff sequence effect_of_implements insist fetch)
open Flow.Linear.Commands (receipt exact_run)
open Flow.ObjectEffect (lift atomic)
open Test262.GeneratorMeta (num key)
open Test262.ProxyForward (inert trapId targetId handlerId otherId links)
open Test262.ProxyUpdate (Memory)
open Test262.ProxyInspect (Section Model Action Expect Probe ops access Support)
open ProxyTransit (V Code named successes)
open ProxyCommit (Methods Models Stage stage Command expect EndpointAt)
open TransferVM (Walk)
variable {h u t : Heap Memory} {s : Section} {k : Key} {a : Action}
  {m : Model} {id : ObjectId} {want : Expect} {xs ys : List Action}

abbrev Plan (A : Type) := Flow.Linear.Code (Heap Memory) A

def methods : Methods Memory :=
  ⟨named "getOwnPropertyDescriptor",named "defineProperty",named "set",
    ProxyTransit.selector inert (fun _ f => decide (f = otherId)) (key "deleteProperty")⟩

theorem models (m : Model) : Models methods (ops m) :=
  ⟨ProxyTransit.names _,ProxyTransit.names _,ProxyTransit.names _,ProxyTransit.selects _ _ _⟩

def own (m : Model) (id : ObjectId) (k : Key) : Plan (Option Descriptor) :=
  successes (ProxyCommit.own (ops m) methods 3 k id)

def read (m : Model) (id : ObjectId) (k : Key) : Plan V :=
  successes (ProxyTransit.readPlain k (.object id) (access m) id)

def keys (id : ObjectId) : Code Memory (List Key) :=
  ProxyTransit.plain links (named "ownKeys")
    (fun i => lift (fun h => Objects.Integrity.ordinary.keys h i)) 3 id

theorem own_eq (m id k h) :
    effect (own m id k) h = Test262.ProxyInspect.own m h id k := by
  rw [own,successes,sequence,effect_of_implements (ProxyCommit.own_iff (models m) 3 k id)]
  unfold Test262.ProxyInspect.own
  cases Objects.Proxies.Forward.Mutations.own (ops m) 3 k h id with
  | none => rfl
  | some x => rcases x with ⟨_|_|_,_⟩ <;> rfl

theorem read_eq (m id k h) :
    effect (read m id k) h = Test262.ProxyInspect.read m h id k := by
  rw [read,successes,sequence,effect_of_implements
    (ProxyTransit.read_plain k (.object id) (access m) id)]
  unfold Test262.ProxyInspect.read
  cases Test262.ProxyForward.readThrough k (.object id) (access m) h id with
  | none => rfl
  | some x => rcases x with ⟨_|_|_,_⟩ <;> rfl

theorem keys_eq (id h) :
    effect (keys id) h = Test262.ProxyInspect.keys h id :=
  effect_of_implements (ProxyTransit.plain_iff (op := Objects.Integrity.ordinary.keys)
    (p := fun i => lift (fun h => Objects.Integrity.ordinary.keys h i))
    (ProxyTransit.names "ownKeys") (fun _ => atomic _) links 3 id) h

theorem own_iff {d} :
    Runs machine (own m id k) h d t ↔
      Objects.Proxies.Forward.Mutations.Reported (ops m) 3 k h id (.normal d,t) :=
  ProxyTransit.succeeded.trans
    ((ProxyCommit.own_iff (models m) 3 k id).trans Objects.Proxies.Forward.Mutations.reported_iff)

end JsProof.JSCert.Registered.InspectTarget
