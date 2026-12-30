import ObjectProxyDispatch
import ObjectDateCallNow
import Test262DateNoSlotRun

/-! The object list is evaluated before entering the loop. The target
is a fresh Date with arbitrary valid current time. Its own Date slot is
not installed on the new Proxy. No handler operation is needed. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
set_option maxHeartbeats 2200000
namespace JsProof.Test262.DateTextBrand
open Objects Dates
open DateNoSlot (realm Ready W)
open GeneratorMeta (key V)
open Dates.CallNow (Reading)

def plain : Object := {prototype:=some realm.objectProto}
def array := Arrays.build (some realm.arrayProto) 0 []
def pattern : Object := {prototype:=some 23, properties:=[(key "lastIndex",.data (.primitive (.number .posZero)) true false false)]}
def reserve := DateNoSlot.initial.push plain none
def literal := reserve.push plain none
def empty := literal.push array none
def regexp := empty.push pattern none
def millis (now : Reading) := Epoch.finite now.milliseconds
def date (now : Reading) := regexp.push (DateRealm.plain realm) (some (millis now))
def handler (now : Reading) := (date now).push plain none
def proxy (now : Reading) := (handler now).push {} none

def targetId := regexp.heap.nodes.length
def handlerId := targetId + 1
def proxyId := handlerId + 1
def links (i : ObjectId) : Proxies.Link :=
  if i = proxyId then .live targetId handlerId else .ordinary

def refs : List V :=
  [.object 24,.object 25,.object 26,.object realm.proto,.object proxyId]

structure Installed (now : Reading) : Prop where
  parent : DateNoSlot.initial.extendsHeap (proxy now)
  ordinary : (proxy now).heap.node 24 = some plain
  emptyArray : Arrays.literal (some realm.arrayProto) [] = some array
  arrayNode : (proxy now).heap.node 25 = some array
  regExp : (proxy now).heap.node 26 = some pattern
  prototype : (proxy now).heap.node realm.proto = some DateNoSlot.proto
  constructor : DateRealm.Created realm regexp (millis now) targetId (date now)
  handlerNode : (proxy now).heap.node handlerId = some plain
  distinct : proxyId ≠ targetId ∧ proxyId ≠ handlerId
  active : links proxyId = .live targetId handlerId
  stored : (proxy now).slot (.object targetId) = some (targetId,millis now)
  missing : (proxy now).slot (.object proxyId) = none

theorem before : DateNoSlot.initial.extendsHeap regexp :=
  World.append (DateNoSlot.initial.pushed plain none).2.2.2
    (World.append (reserve.pushed plain none).2.2.2
      (World.append (literal.pushed array none).2.2.2 (empty.pushed pattern none).2.2.2))

theorem present (now : Reading) : Installed now := by
  have live := (DateNoSlot.ready.keep before).live
  obtain ⟨fresh,node,slot,kept⟩ := regexp.pushed (DateRealm.plain realm) (some (millis now))
  have created : DateRealm.Created realm regexp (millis now) targetId (date now) :=
    ⟨live.instantiable,IntrinsicOwn.HasSlot.read live.ctor,fresh,rfl,⟨node,slot,now.valid⟩,kept⟩
  have tail := World.append ((date now).pushed plain none).2.2.2
    ((handler now).pushed {} none).2.2.2
  exact ⟨World.append before (World.append kept tail),rfl,rfl,rfl,rfl,rfl,created,
    rfl,by decide,rfl,rfl,rfl⟩

end JsProof.Test262.DateTextBrand
