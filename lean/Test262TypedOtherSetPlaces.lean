import Test262TypedOtherSetBox
import ObjectArrayDescriptor
import ObjectArrayCreate
import ObjectStringExotic
import ObjectProxyDispatch

/-!
Projection of the ordinary object, Array, String and Proxy receivers.
An empty String has no virtual index. Defining an Array index goes through
ArraySetLength's index branch. A live Proxy has a single defineProperty
trap which forwards the full fresh descriptor, then checks the resulting
target descriptor. Target method forwarding preserves the original proxy.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedOtherSet
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayIndex (Snapshot Valid Classified)
open Properties (Fields)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArrayStates (targetId target firstId secondId)
open TypedColumn (lane ready normalize Normalized Converts Built image)
open ByteConversions (Column atIndex)
open DataViews (Update History Encoding Admits replay)
open KeyedTable.Read (take word text datum Reader)
open JsProof.Test262.Assignments (ascii)
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1200000
open TypedArrayStates (callbackId)
open TypedArrayWrite (Layout State fromHeap fromView)

inductive Place where
  | child | proxy | limited | array | string
  | plain | closed | accessor (enumerable : Bool) | fixed
  deriving Repr, DecidableEq, Lean.ToExpr

def Place.chain : Place → Bool
  | .child | .proxy | .limited | .array | .string => true
  | _ => false

def Place.id : Place → ObjectId
  | .proxy => 1
  | _ => 0

theorem Place.diff (p : Place) : p.id ≠ targetId := by cases p <;> decide +revert

def Place.start (big : Bool) (key : Key) : Place → Object
  | .array => Arrays.build (some targetId) 0 []
  | .string => {prototype := some targetId, properties := [(Assign.lengthKey,.data (.primitive (.number (.ofNat 0))) false false false)]}
  | .limited => {prototype := some targetId,extensible := false}
  | .child | .proxy => {prototype := some targetId}
  | .plain => {}
  | .closed => {extensible := false}
  | .accessor flag => {properties := [(key,.accessor (some 4) (some 5) flag true)]}
  | .fixed => {properties := [(key,.data (.primitive (scalar big 1)) false false true)]}

def Place.initial (big : Bool) (k : Key) (p : Place) := Heap.mk [p.start big k] 0

def hooks : Proxies.Hooks Nat := { Proxies.inert with
  link := fun _ i => if i = 1 then .live 0 2 else .ordinary
  lookup := fun h handler method =>
    if handler = 2 ∧ method = .define then (.normal (some 3),h)
    else (.normal none,h) }

def trap (key : Key) (d : Fields) : Proxies.Trapped Nat Bool := fun h f handler parent => do
  guard (f = 3 ∧ handler = 2 ∧ parent = 0)
  -- ++counter, Object.defineProperty(target,key,desc), return true
  let invoked := {h with extra := h.extra+1}
  let o ← invoked.node parent
  let t ← Properties.define o key d
  let next := invoked.setNode parent t
  let after ← next.node parent
  guard (d.configurable = some true ∧ after.own key = some d.complete ∧
    (Properties.validate after.extensible (after.own key) d).isSome = true)
  return (.normal true,next)

def Place.define (p : Place) (k : Key) (h : Heap Nat) (d : Fields) :
    Option (Bool × Heap Nat) := do
  if p = .proxy then
    let (.normal b,t) ← Proxies.dispatch hooks .define (fun _ _ => none) (trap k d) h 1 | none
    return (b,t)
  let o ← h.node 0
  if p = .array then
    let (n,w) ← Arrays.lengthOf o
    guard (k.arrayIndex.isSome)
    let updated ← Arrays.element o n w k d
    return (true,h.setNode 0 updated)
  if p = .string then guard (StringIndex.property [] k = none)
  match Properties.define o k d with
  | none => return (false,h)
  | some updated => return (true,h.setNode 0 updated)

def Place.own (p : Place) (k : Key) (h : Heap Nat) : Option Descriptor :=
  match (h.node 0).bind (fun o => o.own k) with
  | some d => some d
  | none => if p = .string then StringIndex.property [] k else none

def Place.backend (p : Place) (k : Key) : Receiver (Heap Nat) :=
  ⟨p.own k,p.define k⟩

def Place.calls (big : Bool) : Calls Nat := fun method self args h =>
  if method = 4 ∧ self = .object 0 ∧ args = []
  then (.normal (.primitive (scalar big 1)),h)
  else (.throwValue (.object 6),h)

def Place.read (p : Place) (big : Bool) (key : Key) (h : Heap Nat) :=
  if p = .proxy then Proxies.get hooks (Place.calls big) h 1 key (.object 1)
  else Objects.get (Place.calls big) h 0 key (.object 0) 1

theorem proxy_own (o : Object) (count : Nat) (k : Key) :
    Proxies.own hooks ⟨[o],count⟩ 1 k = some (.normal (o.own k),⟨[o],count⟩) := rfl

theorem proxy_fallback (h : Heap Nat) (fallback : Proxies.Direct Nat Bool)
    (trap : Proxies.Trapped Nat Bool) :
    Proxies.dispatch hooks .write fallback trap h 1 = fallback h 0 := rfl

theorem forwarded (k : Key) (v : Objects.Value) (count : Nat) :
    perform (Place.proxy.backend k) ⟨[{prototype := some targetId}],count⟩ v .create =
    some (true,⟨[({prototype := some targetId} : Object).put k (.fresh v)],count+1⟩) := by
  let o : Object := {prototype := some targetId}
  have yes : Properties.define o k (create v) = some (o.put k (.fresh v)) :=
    (Properties.create_iff (o:=o) (k:=k) rfl).mpr ⟨rfl,rfl,rfl⟩
  have called : trap k (create v) ⟨[o],count⟩ 3 2 0 =
      some (.normal true,⟨[o.put k (.fresh v)],count+1⟩) := by
    change (do
      let updated ← Properties.define o k (create v)
      let next := Heap.mk [updated] (count+1)
      guard ((create v).configurable = some true ∧ updated.own k = some (create v).complete ∧
        (Properties.validate updated.extensible (updated.own k) (create v)).isSome = true)
      return (Completion.normal true,next)) = _
    rw [yes]
    dsimp only [Bind.bind,Option.bind]
    rw [Object.own_put]
    have ok : (create v).configurable = some true ∧
        some (Descriptor.fresh v) = some (create v).complete ∧
        (Properties.validate (o.put k (.fresh v)).extensible (some (.fresh v)) (create v)).isSome = true :=
      ⟨rfl,rfl,rfl⟩
    rw [guard,ite_eq_left ok]
    rfl
  change (do
    let (.normal b,t) ← trap k (create v) ⟨[o],count⟩ 3 2 0 | none
    return (b,t)) = _
  rw [called]
  rfl
end JsProof.Test262.TypedOtherSet
