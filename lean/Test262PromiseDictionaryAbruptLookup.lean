import Test262PromiseDictionaryAbruptRealm
import Test262PromiseCallableCapture

/-!
Stage 3 draft, PerformPromiseAllKeyed. The original own-key list is obtained once. In this grammar it is either empty or a singleton. A failed descriptor, getter, resolve call or then invocation bypasses all subsequent lookups. There is no iterator and no IteratorClose.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.PromiseDictionaryAbrupt
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open PromiseDictionary (Variant)
open PromiseSurface (ctor)
abbrev ResultOf (A : Type) := Option (Outcome (List Event) A)

inductive Found where
  | aggregate (id : ObjectId)
  | cast (name : Key)

def resolveItem (receiver method : ObjectId) (name : Key) (v : V)
    (state : Memory) : Option (Outcome (List Event) Found) := do
  let state := record (record state (.reserve name)) (.cast (.object receiver) v)
  if method = poisonId then return raising method (.object receiver) [v] state
  guard (method = nativeId ∧ receiver = ctor ∧ v = .object promiseId)
  let observed ← read state promiseId (key "constructor")
  observed.bind fun actual t => do
    guard (actual = .object receiver)
    return (.normal (.cast name),t)

def entry (i receiver method : ObjectId) (name : Key) (h : Memory) : Option (Outcome (List Event) Found) := do
  let own ← Proxies.own hooks (record h (.descriptor i name)) i name
  own.bind fun current s => do
    let some desc := current | none
    guard desc.enumerable
    let value ← read (record s (.read i name)) i name
    value.bind (resolveItem receiver method name)

def acquire (site : Site) : Option (Outcome (List Event) Found) := do
  let h ← heap site
  let r := site.receiver
  let i := site.input
  let method ← read (record h (.getResolve r)) r resolveField
  method.bind fun f h => do
    let .object id := f | none
    guard (id = nativeId ∨ id = poisonId)
    let keys ← Proxies.keys hooks (record h (.keys i)) i
    keys.bind fun ks h => match ks with
      | [] =>
        let (result,t) := h.allocate {}
        some (.normal (.aggregate result),record t (.result result))
      | [name] => entry i r id name h
      | _ => none

def arguments (op : Variant) (h : Memory) :=
  let w := {PromiseSurface.initial .plain with heap:=⟨h.nodes,()⟩}
  PromiseCallable.subscribe w 0 (match op with | .all => .all | .settled => .settled false)

def second (args : PromiseCallable.Arguments) :=
  match args.rejected with
  | none => rejectId
  | some other => other.id

def send (op : Variant) (h : Memory) : Option (Outcome (List Event) Unit) := do
  let q := arguments op h
  let some ok := q.arguments.fulfilled | none
  let args := [Objects.Value.object ok.id,.object (second q.arguments)]
  let receiver := Objects.Value.object promiseId
  let h := record {h with nodes:=q.world.heap.nodes} (.createPair ok.index)
  let method ← read (record h (.getThen promiseId)) promiseId thenField
  method.bind fun method h => do
    let .object id := method | none
    return raising id receiver args h

theorem paired (h : Memory) :
    let a := (arguments .settled h).arguments
    ∃ left right, a.fulfilled = some left ∧ a.rejected = some right ∧
      left.id ≠ right.id ∧ left.index = right.index ∧ left.cell = right.cell :=
  PromiseCallable.shared_cell _ 0 false

theorem single (h : Memory) :
    let a := (arguments .all h).arguments
    a.rejected = none ∧ second a = rejectId := ⟨rfl,rfl⟩

theorem first_abrupt {A B : Type} (v : V) (h : Memory)
    (rest : A → Memory → ResultOf B) :
    Outcome.bind (.throwValue v,h) rest = some (.throwValue v,h) := rfl

def trace (site : Site) (op : Variant) : List Event :=
  let i := site.input
  let r := site.receiver
  let beginTrace := [Event.getResolve r]
  let snapshot := beginTrace ++ [.keys i]
  let check := snapshot ++ [.descriptor i k,.read i k]
  let reserved := check ++ [.reserve k]
  let enter := Event.enter poisonId
  let castTrace := reserved ++ [.cast (.object r) (.object promiseId),.createPair 0,.getThen promiseId]
  match site with
  | .getResolve => beginTrace ++ [enter (.object r) []]
  | .keys => snapshot ++ [.trap handlerId (key "ownKeys"),enter (.object handlerId) [.object targetId]]
  | .descriptor => snapshot ++ [.trap handlerId (key "ownKeys"),.descriptor i k,
      .trap handlerId (key "getOwnPropertyDescriptor"),enter (.object handlerId) [.object targetId,str "key"]]
  | .read => check ++ [enter (.object i) []]
  | .callResolve => reserved ++ [.cast (.object r) (num 1),enter (.object r) [num 1]]
  | .getThen => castTrace ++ [enter (.object promiseId) []]
  | .callThen => castTrace ++ [enter (.object promiseId)
      [.object 28,.object (match op with | .all => rejectId | .settled => 29)]]
  | .finalResolve => snapshot ++ [.result 28]

theorem fresh_dictionary :
    ∃ h, acquire .finalResolve = some (.normal (.aggregate 28),h) ∧
      h.node 28 = some {} ∧ ({} : Object).prototype = none := ⟨_,rfl,rfl,rfl⟩
end JsProof.Test262.PromiseDictionaryAbrupt
