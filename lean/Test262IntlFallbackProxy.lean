import Test262IntlFallbackLink
import ObjectProxyQueries
import ObjectIntlResolved

/-!
ECMA-402 UnwrapNumberFormat / UnwrapDateTimeFormat. A proxy does not
inherit the initialized internal slot. The absent [[GetPrototypeOf]]
trap forwards to the target. The get trap stores its key before the
read and the frozen descriptor constrains the trap result.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlFallback
open Values Objects


namespace Trap
open Intl.Legacy (Family)
open IntlLegacy (receiverId receiverValue createdId resolvedId poison)
open IntlConstruction (ctor proto callId access plain)
open GeneratorMeta (fn key Store)
open Proxies.Forward

def methodId := 18
def handlerId := 19
def proxyId := 20
def localId := 21
def proxy : Objects.Value := .object proxyId
def handler := plain.put (key "get") (.fresh (.object methodId))
def cell (x : Objects.Value) := plain.put (key "symbol") (.fresh x)

def start (f : Family) (r : Realm) : Store :=
  let h := ((result r f).allocate (fn IntlConstruction.functionProto "get" 2)).2
  let h := (h.allocate handler).2
  let h := (h.allocate plain).2
  (h.allocate (cell (.primitive .null))).2

def record (s : SymbolId) (h : Store) := h.setNode localId (cell (.symbol s))
def finish (f : Family) (r : Realm) := record r.id (start f r)

def links : Links Unit := fun _ i =>
  if i = proxyId then .live receiverId handlerId else .ordinary

def lookup (name : String) : Lookup Unit :=
  ordinaryLookup poison (fun _ i => decide (i = methodId)) (key name)

def parent : HasInstance.Read Unit :=
  through links (lookup "getPrototypeOf") (fun h i => do
    let o ← h.node i
    return (.normal o.prototype,h)) (fun _ _ _ _ => none) 2

def queries : Queries Unit where
  links := links
  readMethod := lookup "get"
  hasMethod := lookup "has"
  accessors := poison
  trap h m self args := do
    guard (m = methodId ∧ self = .object handlerId)
    let [.object target,.symbol s,.object receiver] := args | none
    guard (target = receiverId ∧ receiver = proxyId)
    Objects.get poison (record s h) target (.symbol s) (.object target) 1

def ops (r : Realm) : Intl.Legacy.Ops Unit where
  ctor := ctor
  legacy := r.id
  ordinary := { r.ops.ordinary with walk := fun h i p => HasInstance.follow parent p 1 h i }
  lookup h i k := read queries k (.object i) 2 h i

structure Forwarded (f : Family) (r : Realm) : Prop where
  noHook : lookup "getPrototypeOf" (start f r) handlerId = some (.normal none,start f r)
  parentFound : HasInstance.Visited parent proto (start f r) proxyId (.normal true,start f r)
  belongs : HasInstance.ResultOf (ops r).ordinary (start f r) (.object ctor) proxy
    (.normal true,start f r)
  selected : lookup "get" (start f r) handlerId = some (.normal (some methodId),start f r)
  ran : queries.trap (start f r) methodId (.object handlerId) [receiverValue,.symbol r.id,proxy] =
    some (.normal inside,finish f r)
  readKey : read queries r.key proxy 2 (start f r) proxyId = some (.normal inside,finish f r)
  dishonest : Proxies.honorsRead receiverValue ((linked r).own r.key) = false
  localValue : Get poison (finish f r) localId (key "symbol") (.object localId) 1
    (.normal (.symbol r.id),finish f r)

theorem forwarded (f : Family) (r : Realm) : Forwarded f r := by
  have selected : lookup "get" (start f r) handlerId = some (.normal (some methodId),start f r) := by
    cases r <;> cases f <;> kernel_rfl
  have ran : queries.trap (start f r) methodId (.object handlerId)
      [receiverValue,.symbol r.id,proxy] = some (.normal inside,finish f r) := by
    cases r <;> cases f <;> kernel_rfl
  refine ⟨?_,HasInstance.visited (n:=1) ?_,HasInstance.run_iff.mp ?_,selected,ran,
    ?_,?_,get_iff.mpr ?_⟩
  · cases r <;> cases f <;> kernel_rfl
  · cases r <;> cases f <;> kernel_rfl
  · cases r <;> cases f <;> kernel_rfl
  · have stored : (finish f r).node receiverId = some (linked r) := by
      cases r <;> cases f <;> kernel_rfl
    rw [selected_get (q:=queries) (h:=start f r) (t:=start f r)
      (u:=finish f r) (f:=methodId) (k:=r.key) (self:=proxy) (v:=inside) (i:=proxyId)
      (target:=receiverId) (owner:=handlerId)
      (obj:=linked r) rfl selected rfl ran stored,(chained f r).descriptor]
    rfl
  · rw [(chained f r).descriptor]; rfl
  · cases r <;> cases f <;> kernel_rfl

end Trap
end JsProof.Test262.IntlFallback
