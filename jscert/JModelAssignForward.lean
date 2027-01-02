import JModelAssignReceiver

/-! For a forwarded assignment, the holder of an inherited accessor
can differ from both the ordinary lookup base and the receiver. -/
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

def receiver (ops : Hooks S) (m : Port S) (id : ObjectId) (k : Key) (v : V) :
    Fields → Code S Bool
  | none | some (.data _ true ..) => writeData ops m id k v
  | d => Flow.OrdinaryAccess.write m.fire k v (.object id) d

def response (ops : Hooks S) (call : Objects.Calls S) (id : ObjectId) (k : Key) (v : V)
    (d : Fields) (h : Heap S) :=
  match d with
  | none | some (.data _ true ..) => Objects.Proxies.proxyData ops h id k v
  | _ => Objects.writeDescriptor call h k v (.object id) d

theorem response_iff (ok : Models m ops call) (id k v d) :
    Implements machine (receiver ops m id k v d) (response ops call id k v d) := by
  rcases d with _|⟨_|_⟩
  · exact write_data ok id k v
  · rename_i old w e c
    cases w with
    | false => exact Flow.OrdinaryAccess.write_iff ok.fire k v (.object id) (some (.data old false e c))
    | true => exact write_data ok id k v
  · rename_i getter setter e c
    exact Flow.OrdinaryAccess.write_iff ok.fire k v (.object id) (some (.accessor getter setter e c))

def forwarded (ops : Hooks S) (m : Port S) (base : ObjectId) (k : Key) (v : V)
    (id : ObjectId) : Code S Bool :=
  .read fun h => (Flow.OrdinaryAccess.lookup base k h.nodes.length).bind fun hit =>
    receiver ops m id k v (hit.map Objects.Found.descriptor)

theorem forwarded_iff (ok : Models m ops call) (base k v id) :
    Implements machine (forwarded ops m base k v id) (fun h =>
      Objects.Proxies.withProxyReceiver ops call h base k v id) := by
  intro h out t
  rw [forwarded,Runs.read_iff,Flow.OrdinaryAccess.after_lookup
    (k := receiver ops m id k v) (f := response ops call id k v) _ _ _ (response_iff ok id k v)]
  dsimp only [Objects.Proxies.withProxyReceiver]
  cases Objects.search h base k h.nodes.length with
  | none => rfl
  | some hit =>
    dsimp only [Option.bind_eq_bind,Option.bind_some,response]
    cases hit.map Objects.Found.descriptor with
    | none => rfl
    | some d => rcases d with ⟨_,_|_,_,_⟩|⟨_,_,_,_⟩ <;> rfl

def ordinary (ops : Hooks S) (m : Port S) (k : Key) (v r : V) (base : ObjectId) : Code S Bool :=
  .read fun h =>
    let direct := Flow.OrdinaryAccess.set m.fire base k v r h.nodes.length
    match r with
    | .object id =>
      match ops.link h id with
      | .ordinary => direct
      | _ => forwarded ops m base k v id
    | _ => direct

theorem ordinary_iff (ok : Models m ops call) (k v r base) :
    Implements machine (ordinary ops m k v r base) (fun h =>
      Objects.Proxies.toOrdinary ops call k v r h base) := by
  intro h out t
  dsimp only [ordinary,Objects.Proxies.toOrdinary]
  rw [Runs.read_iff]
  cases r with
  | object id =>
    dsimp only
    cases ops.link h id with
    | ordinary => exact Flow.OrdinaryAccess.set_iff ok.fire base k v (.object id) h.nodes.length
    | _ => exact forwarded_iff ok base k v id
  | _ => exact Flow.OrdinaryAccess.set_iff ok.fire base k v _ h.nodes.length

end JsProof.JSCert.Registered.ProxyTransfer
