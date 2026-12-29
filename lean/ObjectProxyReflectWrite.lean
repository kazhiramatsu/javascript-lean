import ObjectProxySet
import ObjectIntegrityProxy
import ObjectArrayForward

/-!
OrdinarySetWithOwnDescriptor on an ordinary target, preserving the
receiver through custom [[GetOwnProperty]] and [[DefineOwnProperty]].
The latter is allowed to trigger a defineProperty trap. It receives a
partial descriptor for writable own data and a full descriptor for a
new key. ECMA-262 (2025) §§10.1.9.2, 10.5.5–6, 28.1.12.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Objects.Proxies.ReflectWrite

variable {S : Type}
abbrev API (S : Type) := Integrity.Proxy.Hooks S

def update (api : API S) (receiver : ObjectId) (k : Key) (v : Value) :
    Option Descriptor → Heap S → Option (Outcome S Bool)
  | none,h => Integrity.Proxy.define api h receiver k (Arrays.Forward.fresh v)
  | some (.data _ true ..),h => Integrity.Proxy.define api h receiver k (Arrays.Forward.only v)
  | _,h => some (.normal false,h)

def reflect (api : API S) (call : Calls S) (h : Heap S) (target : ObjectId) (k : Key)
    (v : Value) (receiver : ObjectId) : Option (Outcome S Bool) :=
  if api.base.link h target = .ordinary then
    (search h target k h.nodes.length).bind fun hit =>
      let found := hit.map Found.descriptor
      match found with
      | none | some (.data _ true ..) =>
        (own api.base h receiver k).bind fun ownD => ownD.bind (update api receiver k v)
      | _ => writeDescriptor call h k v (.object receiver) found
  else none

variable {api : API S} {call : Calls S} {h t : Heap S} {target receiver : ObjectId}
  {k : Key} {old v : Value} {d : Option Descriptor} {e c : Bool}

theorem absent (plain : api.base.link h target = .ordinary)
    (missing : search h target k h.nodes.length = some none)
    (reported : own api.base h receiver k = some (.normal d,t)) :
    reflect api call h target k v receiver = update api receiver k v d t := by
  rw [reflect,ite_eq_left plain,missing]
  change (own api.base h receiver k).bind (fun a => a.bind (update api receiver k v)) = _
  rw [reported]
  rfl

theorem writable {holder : ObjectId} (plain : api.base.link h target = .ordinary)
    (found : search h target k h.nodes.length = some (some ⟨holder,.data old true e c⟩))
    (reported : own api.base h receiver k = some (.normal d,t)) :
    reflect api call h target k v receiver = update api receiver k v d t := by
  rw [reflect,ite_eq_left plain,found]
  change (own api.base h receiver k).bind (fun a => a.bind (update api receiver k v)) = _
  rw [reported]
  rfl

theorem new_key (plain : api.base.link h target = .ordinary)
    (missing : search h target k h.nodes.length = some none)
    (reported : own api.base h receiver k = some (.normal none,t)) :
    reflect api call h target k v receiver =
      Integrity.Proxy.define api t receiver k (Arrays.Forward.fresh v) :=
  absent plain missing reported

theorem same_key (plain : api.base.link h target = .ordinary)
    (found : search h target k h.nodes.length = some (some ⟨target,.data old true e c⟩))
    (reported : own api.base h receiver k = some (.normal (some (.data old true e c)),t)) :
    reflect api call h target k v receiver =
      Integrity.Proxy.define api t receiver k (Arrays.Forward.only v) :=
  writable plain found reported


end JsProof.Objects.Proxies.ReflectWrite
