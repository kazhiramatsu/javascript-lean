import JModelAssignReport

/-! A missing set trap can still trigger the receiver's own-property
and define-property lookups. The former may be virtual, so define
must check the actual target again. A custom define trap remains
outside this fragment. -/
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
open Objects.Proxies (Definition replacement)

def own (ops : Hooks S) (m : Port S) (base : ObjectId) (k : Key) : Code S Fields :=
  dispatch ops.link base (fun i => m.lookup i .own) (fun i => fetch i (fun o => o.own k))
    fun f i t => next (m.own f i t k) (snapshot m t k)

theorem own_iff (ok : Models m ops call) (base k) :
    Implements machine (own ops m base k) (fun h => Objects.Proxies.own ops h base k) :=
  dispatch_iff ops .own base
    (direct := fun i => fetch i (fun o => o.own k))
    (ordinary := fun h i => (h.node i).map (fun o => (.normal (Object.own o k),h)))
    (trapped := fun h f i t => (ops.own h f i t k).bind fun r after => do
      let o ← after.node t
      Objects.Proxies.finishReport ops k o after r)
    (fun i => ok.lookup i .own) (fun id => fetch_iff id (fun o => o.own k))
    (fun f i t => chain (ok.own f i t k) (fun r => snapshot_iff ok t k r))

def replace (mode : Definition) (k : Key) (v : V) (target : ObjectId) : Code S Bool :=
  .read fun h => Flow.Linear.fetch (h.node target) fun o =>
    match replacement mode o k v with
    | none => .done (.normal false)
    | some d => .write (h.setNode target (o.put k d)) (.done (.normal true))

theorem replace_iff (mode k v id) :
    Implements machine (replace mode k v id) (fun h : Heap S =>
      Objects.Proxies.ordinaryDefine mode k v h id) := by
  intro h out t
  rw [runs_iff]
  dsimp only [replace,effect,Objects.Proxies.ordinaryDefine]
  cases h.node id with
  | none => rfl
  | some o =>
    dsimp only [Flow.Linear.fetch,Option.bind_eq_bind,Option.bind_some]
    cases replacement mode o k v <;> rfl

def define (ops : Hooks S) (m : Port S) (mode : Definition) (k : Key)
    (v : V) (i : ObjectId) : Code S Bool :=
  dispatch ops.link i (fun j => m.lookup j .define) (replace mode k v)
    fun _ _ _ => .blocked "custom definition"

theorem define_iff (ok : Models m ops call) (mode k v id) :
    Implements machine (define ops m mode k v id)
      (fun h => Objects.Proxies.define ops mode k v h id) :=
  dispatch_iff ops .define id
    (direct := replace mode k v) (ordinary := Objects.Proxies.ordinaryDefine mode k v)
    (trap := fun _ _ _ => .blocked "custom definition") (trapped := fun _ _ _ _ => none)
    (fun i => ok.lookup i .define) (replace_iff mode k v)
    (fun _ _ _ => Implements.blocked _)

def onReceiver (ops : Hooks S) (m : Port S) (id : ObjectId) (k : Key)
    (v : V) : Fields → Code S Bool
  | some (.accessor ..) | some (.data _ false ..) => .done (.normal false)
  | some (.data _ true ..) => define ops m .valueOnly k v id
  | none => define ops m .fresh k v id

theorem receiver_iff (ok : Models m ops call) (id k v d) :
    Implements machine (onReceiver ops m id k v d)
      (Objects.Proxies.afterReceiver ops id k v d) := by
  rcases d with _|⟨_|_⟩
  · exact define_iff ok .fresh k v id
  · rename_i old w e c
    cases w with
    | false => exact Implements.done _
    | true => exact define_iff ok .valueOnly k v id
  · exact Implements.done _

def writeData (ops : Hooks S) (m : Port S) (id : ObjectId) (k : Key) (v : V) : Code S Bool :=
  next (own ops m id k) (onReceiver ops m id k v)

theorem write_data (ok : Models m ops call) (id k v) :
    Implements machine (writeData ops m id k v) (fun h => Objects.Proxies.proxyData ops h id k v) :=
  chain (own_iff ok id k) (receiver_iff ok id k v)

end JsProof.JSCert.Registered.ProxyTransfer
