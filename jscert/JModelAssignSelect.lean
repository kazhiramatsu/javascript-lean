import JModelAssignPort

/-! A proxy can supply keys in a different order. Only a successful
validation against the post-trap target exposes that list. The receive
value for the subsequent Get stays independent of its search base. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.ProxyTransfer
open Objects (ObjectId Key Descriptor Heap Object Outcome)
open Objects.Proxies (Link Method Report Hooks)
open Flow (Runs)
open Flow.Linear (effect machine runs_iff effect_of_implements)
open Flow.Effect (Implements)
open Flow.ObjectEffect (next chain)
open Flow.ProxyEffect (dispatch dispatch_iff)
variable {S A B : Type} {ops : Hooks S} {call : Objects.Calls S}
variable {m : Port S}
open Objects.Proxies (checked honorsKeys honorsOwn honorsWrite)

def fetch (id : ObjectId) (project : Object → A) : Code S A :=
  .read fun h =>
    match h.node id with
    | none => .blocked "missing target"
    | some o => .done (.normal (project o))

theorem fetch_iff (id : ObjectId) (project : Object → A) :
    Implements machine (fetch id project) (fun h : Heap S =>
      (h.node id).map (fun o => (.normal (project o),h))) := by
  intro h out t
  rw [runs_iff,fetch,effect]
  dsimp only
  cases h.node id <;> rfl

def keys (ops : Hooks S) (m : Port S) (base : ObjectId) : Code S (List Key) :=
  dispatch ops.link base (fun i => m.lookup i .keys) (fun i => fetch i Object.ownKeys)
    fun f i t => Flow.ProxyEffect.validate t (m.keys f i t) honorsKeys

theorem keys_iff (ok : Models m ops call) (base) :
    Implements machine (keys ops m base) (fun h => Objects.Proxies.keys ops h base) :=
  dispatch_iff ops .keys base
    (direct := fun i => fetch i Object.ownKeys)
    (ordinary := fun h i => (h.node i).map (fun o => (.normal (Object.ownKeys o),h)))
    (trapped := fun h f i t => Objects.Proxies.validate t (ops.keys h f i t) honorsKeys)
    (fun i => ok.lookup i .keys) (fun id => fetch_iff id Object.ownKeys)
    (fun f i t => Flow.ProxyEffect.validate_iff t _ (ok.keys f i t))

def read (ops : Hooks S) (m : Port S) (base : ObjectId) (k : Key) (r : V) : Code S V :=
  Flow.ProxyEffect.Reader.single ⟨(fun id => m.lookup id .read),m.read,m.fire⟩ ops.link k r base

theorem read_iff (ok : Models m ops call) (base k r) :
    Implements machine (read ops m base k r)
      (fun h => Objects.Proxies.get ops call h base k r) :=
  Flow.ProxyEffect.single_iff
    (m := ⟨(fun id => m.lookup id .read),m.read,m.fire⟩)
    ⟨(fun id => ok.lookup id .read),ok.read,ok.fire⟩ k r base

end JsProof.JSCert.Registered.ProxyTransfer
