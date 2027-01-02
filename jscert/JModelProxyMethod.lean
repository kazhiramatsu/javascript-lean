import JModelProxyEndpoint
import Test262ProxyForwardRealm

/-! GetMethod runs an actual ordinary get through the heap and
checks callability on the resulting heap. Undefined and null both
mean that dispatch should continue to the next target. -/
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
open Objects.Proxies.Forward (ordinaryLookup methodValue)
open Flow.OrdinaryAccess (Dispatcher Dispatches)

def call (fn : Objects.Calls S) : Dispatcher S Empty Empty :=
  fun f self args => .read fun h =>
    let (answer,t) := fn f self args h
    .write t (.done answer)

theorem called (fn : Objects.Calls S) : Dispatches machine (call fn) fn := by
  intro f self args h a t
  rw [runs_iff]
  rfl

def get (fn : Objects.Calls S) (k : Key) (r : V) (i : ObjectId) : Code S V :=
  .read fun h => Flow.OrdinaryAccess.get (call fn) i k r h.nodes.length

theorem get_iff (fn : Objects.Calls S) (k r i) :
    Implements machine (get fn k r i) (fun h => Objects.get fn h i k r h.nodes.length) := by
  intro h out t
  rw [get,Runs.read_iff]
  exact Flow.OrdinaryAccess.get_iff (called fn) i k r h.nodes.length

def choose (eligible : Enabled S) : V → Code S (Option ObjectId)
  | .primitive .undef | .primitive .null => .done (.normal none)
  | .object f => .read fun h =>
    if eligible h f then .done (.normal (some f)) else .done .typeError
  | _ => .done .typeError

theorem decodes (eligible : Enabled S) (x) :
    Implements machine (choose eligible x) (fun h => some (methodValue eligible h x)) := by
  intro h out t
  rw [runs_iff]
  cases x with
  | primitive d => cases d <;> rfl
  | symbol => rfl
  | object f =>
    dsimp only [methodValue,choose,effect]
    cases eligible h f <;> rfl

def selector (fn : Objects.Calls S) (eligible : Enabled S) (k : Key) : Select S :=
  fun id => next (get fn k (.object id) id) (choose eligible)

theorem selects (fn : Objects.Calls S) (eligible k) :
    Selects (selector fn eligible k) (ordinaryLookup fn eligible k) :=
  fun id => chain (get_iff fn k (.object id) id) (decodes eligible)

def named (name : String) : Select S :=
  selector Test262.ProxyForward.inert Test262.ProxyForward.eligibleTrap (Test262.GeneratorMeta.key name)

theorem names (name : String) :
    Selects (named (S := S) name) (Test262.ProxyForward.lookup name) :=
  selects _ _ _

end JsProof.JSCert.Registered.ProxyTransit
