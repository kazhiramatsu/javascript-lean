import Test262ProxyCreateStore
import Test262JSONStringify
import ObjectProxyChainOwn

/-! A private proxy and its handler. Exposed values are noncallable.
The only accepted revocable declaration immediately calls its own
revoker and later reads only the result record's proxy field. The
compact binding retains that alias, not the record's identity. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.JSONStringProxy
open Objects
open GeneratorMeta (key ascii)
open Values (Text)
open JSONStringRealm (State)

inductive Style where
  | blank
  | index (length : Nat)
  | object (keys : List Text) (read value : Nat) (writable enumerable configurable : Bool)
  deriving Repr, Lean.ToExpr

inductive Form where
  | direct
  | revoked (foreign : Bool)
  deriving Repr, Lean.ToExpr

inductive Lifetime where
  | permanent
  | attached (revoker : ObjectId)
  | cleared (revoker : ObjectId)

structure Slot where
  proxy : ObjectId
  target : ObjectId
  owner : ObjectId
  style : Style
  life : Lifetime := .permanent
  foreign : Bool := false

def Slot.revoke (slot : Slot) : Slot :=
  match slot.life with
  | .attached f => {slot with life := .cleared f}
  | _ => slot

def Slot.link (slot : Slot) : Proxies.Link :=
  match slot.life with
  | .cleared _ => .revoked
  | _ => .live slot.target slot.owner

def Slot.view (slot : Slot) (locate : ObjectId → ProxyCreate.Entity) :=
  let start := ProxyCreate.Cell.start .ordinary (locate slot.target) (locate slot.owner)
  match slot.life with
  | .permanent => start none
  | .attached f => start (some f)
  | .cleared f => (start (some f)).revoke

theorem revocation {slot : Slot} (locate : ObjectId → ProxyCreate.Entity) :
    slot.revoke.view locate = (slot.view locate).revoke ∧
    (slot.revoke.view locate).Linked ∧ slot.revoke.revoke = slot.revoke := by
  cases slot with
  | mk _ _ _ _ life _ => cases life <;> exact ⟨rfl,rfl,rfl⟩

theorem slots_cleared {slot : Slot} (locate : ObjectId → ProxyCreate.Entity) :
    slot.link = .revoked ↔ (slot.view locate).slots = none := by
  cases slot with
  | mk _ _ _ _ life _ =>
    cases life <;> constructor <;> intro eq <;> first | rfl | cases eq

def resultRecord (proxy revoker : ObjectId) :=
  ((Reviver.fresh 0).put (key "proxy") (.fresh (.object proxy))).put
    (key "revoke") (.fresh (.object revoker))

theorem record_alias (proxy revoker : ObjectId) :
    (resultRecord proxy revoker).own (key "proxy") = some (.fresh (.object proxy)) ∧
    (resultRecord proxy revoker).own (key "revoke") = some (.fresh (.object revoker)) :=
  ⟨rfl,rfl⟩

def Slot.fn (slot : Slot) : Proxies.Method → Option ObjectId
  | .read => match slot.style with
    | .blank => none
    | _ => some (slot.owner+1)
  | .own => match slot.style with
    | .object .. => some (slot.owner+2)
    | _ => none
  | .keys => match slot.style with
    | .object .. => some (slot.owner+3)
    | _ => none
  | _ => none

def handler (base : ObjectId) (style : Style) : Object :=
  let empty := Reviver.fresh 0
  let getter := empty.put (key "get") (.fresh (.object (base+1)))
  match style with
  | .blank => empty
  | .index _ => getter
  | .object .. =>
    (getter.put (key "getOwnPropertyDescriptor") (.fresh (.object (base+2)))).put
      (key "ownKeys") (.fresh (.object (base+3)))

theorem installed (slot : Slot) :
    let h := handler slot.owner slot.style
    let ref := fun id => Descriptor.fresh (.object id)
    h.own (key "get") = (slot.fn .read).map ref ∧
    h.own (key "getOwnPropertyDescriptor") = (slot.fn .own).map ref ∧
    h.own (key "ownKeys") = (slot.fn .keys).map ref := by
  cases slot with
  | mk _ _ _ style _ _ => cases style <;> exact ⟨rfl,rfl,rfl⟩

def create (s : State) (target : ObjectId) (style : Style) (form : Form) : Slot × State :=
  let owner := s.nodes.length
  let functions : List Object := match style with
    | .blank => []
    | .index _ => [{}]
    | .object .. => [{},{},{}]
  let nodes := s.nodes ++ (handler owner style :: functions)
  let proxy := nodes.length
  let h := {s with nodes := nodes ++ [{}]}
  let slot : Slot := {proxy,target,owner,style}
  match form with
  | .direct => (slot,h)
  | .revoked foreign =>
    let (f,t) := h.allocate {}
    let (_,t) := t.allocate (resultRecord proxy f)
    let attached := {slot with life := .attached f,foreign}
    (attached.revoke,t)

theorem created_revoked (s target style foreign) :
    (create s target style (.revoked foreign)).1.link = .revoked := rfl

theorem created_direct (s target style) :
    (create s target style .direct).1.link = .live target s.nodes.length := rfl

end JsProof.Test262.JSONStringProxy
