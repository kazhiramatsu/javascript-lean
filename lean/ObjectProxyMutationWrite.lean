import ObjectProxyMutation

/-!
§§10.1.9, 10.5.9. An ordinary target and its ordinary prototype chain
participate in the lookup. A setter consumes the original receiver.
Writable data uses two separate internal operations on that receiver,
with the second operation starting in the heap left by the first one.
The receiver's forwarding budget is independent of the target's.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Proxies.Forward
open Values

variable {S : Type}

namespace Mutations

def update (api : API S) (fuel receiver : Nat) (k : Key) (v : Value) :
    Option Descriptor → Heap S → Option (Outcome S Bool)
  | none,h => define api fuel k (Arrays.Forward.fresh v) h receiver
  | some (.data _ true ..),h => define api fuel k (Arrays.Forward.only v) h receiver
  | _,h => some (.normal false,h)

def writeBase (api : API S) (fuel receiver : Nat) (k : Key) (v : Value) :
    Direct S Bool := fun h target =>
  (search h target k h.nodes.length).bind fun hit =>
    let found := hit.map Found.descriptor
    match found with
    | none | some (.data _ true ..) =>
      (own api fuel k h receiver).bind fun d => d.bind (update api fuel receiver k v)
    | _ => writeDescriptor api.accessors h k v (.object receiver) found

def writeTrap (api : API S) (receiver : ObjectId) (k : Key) (v : Value) :
    Trapped S Bool := fun h f owner target => do
  guard (api.links h target = .ordinary)
  let out ← api.call h f (.object owner) [.object target,Presence.keyValue k,v,.object receiver]
  finishWrite target k v (out.map Properties.truthy)

def write (api : API S) (budget steps receiver : Nat) (k : Key) (v : Value) : Direct S Bool :=
  through api.links (api.select .write) (writeBase api budget receiver k v)
    (writeTrap api receiver k v) steps

def Written (api : API S) (budget steps receiver : Nat) (k : Key) (v : Value)
    (h : Heap S) (i : ObjectId) (out : Outcome S Bool) :=
  Dispatched api.links (api.select .write) (writeBase api budget receiver k v)
    (writeTrap api receiver k v) steps h i out

variable {api : API S} {h t : Heap S} {i target owner f receiver holder : ObjectId}
  {k : Key} {v old : Value} {budget n : Nat} {out : Outcome S Bool}
  {d : Option Descriptor} {e c : Bool}

theorem write_iff : write api budget n receiver k v h i = some out ↔
    Written api budget n receiver k v h i out := through_iff

theorem write_forwards (live : api.links h i = .live target owner)
    (miss : api.select .write h owner = some (.normal none,t)) :
    write api budget (n+1) receiver k v h i = write api budget n receiver k v t target :=
  only_target live miss

theorem setter {g : Option ObjectId}
    (found : search h target k h.nodes.length = some (some ⟨holder,.accessor g (some f) e c⟩)) :
    writeBase api budget receiver k v h target =
    some ((api.accessors f (.object receiver) [v] h).map fun _ => true) := by
  rw [writeBase,found];rfl

theorem getter_only {g : Option ObjectId}
    (found : search h target k h.nodes.length = some (some ⟨holder,.accessor g none e c⟩)) :
    writeBase api budget receiver k v h target = some (.normal false,h) := by
  rw [writeBase,found];rfl

theorem absent (missing : search h target k h.nodes.length = some none)
    (reported : own api budget k h receiver = some (.normal d,t)) :
    writeBase api budget receiver k v h target = update api budget receiver k v d t := by
  rw [writeBase,missing]
  change (own api budget k h receiver).bind (fun a => a.bind (update api budget receiver k v)) = _
  rw [reported]
  rfl

theorem writable
    (found : search h target k h.nodes.length = some (some ⟨holder,.data old true e c⟩))
    (reported : own api budget k h receiver = some (.normal d,t)) :
    writeBase api budget receiver k v h target = update api budget receiver k v d t := by
  rw [writeBase,found]
  change (own api budget k h receiver).bind (fun a => a.bind (update api budget receiver k v)) = _
  rw [reported]
  rfl

theorem same_value
    (found : search h target k h.nodes.length = some (some ⟨target,.data v true e c⟩))
    (reported : own api budget k h receiver = some (.normal (some (.data v true e c)),t)) :
    writeBase api budget receiver k v h target =
    define api budget k (Arrays.Forward.only v) t receiver := writable found reported

theorem new_key (missing : search h target k h.nodes.length = some none)
    (reported : own api budget k h receiver = some (.normal none,t)) :
    writeBase api budget receiver k v h target =
    define api budget k (Arrays.Forward.fresh v) t receiver := absent missing reported


end Mutations

end JsProof.Objects.Proxies.Forward
