import Test262ProxyDelegateSyntax
import ObjectHasInstanceWalk

/-!
Base constructors resolve newTarget.prototype through both proxies.
An invoked bound constructor substitutes its target only on exact
identity. Reflect.construct with an unrelated newTarget therefore
creates the inherited getter on the right prototype chain.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ProxyDelegate
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open GeneratorMeta (ascii hidden fn)
open Objects.Proxies
open Assign (indexKey lengthKey)
open ProxyForward (Entry initial objectProto functionProto arrayProto callId targetId handlerId
  innerId outerOwner outerId contextId otherId resultId plain links inert invokes
  readThrough getThrough)
open ClassDefinition (Callable Constructible)

def Creator.unbound : Creator → ObjectId
  | .bound _ => baseId
  | _ => targetId

def Creator.proto : Creator → ObjectId
  | .array => arrayProto
  | _ => baseProto

def Creator.slot : Creator → String
  | .plain => "arg"
  | .bound _ => "sum"
  | .array => "length"

def Creator.mark : Creator → String
  | .array => "isMyArray"
  | _ => "isBar"

def Creator.ctor (kind : Creator) :=
  fn functionProto "base" 1 [hidden "prototype" (.object kind.proto) false false]

def Creator.setup (kind : Creator) (e : Entry) : Memory :=
  let original := match kind with
    | .bound _ => fn functionProto "bound Foo" 1
    | _ => kind.ctor
  let base := match kind with
    | .bound _ => kind.ctor
    | _ => ProxyForward.plain
  let subclass := fn kind.unbound "derived" 0 [hidden "prototype" (.object subProto) false false]
  let derived : Object := {prototype := some kind.proto,properties :=
    [(key kind.mark,.accessor (some getterId) none false true)]}
  ProxyForward.initial {} original .absent e ProxyForward.plain subclass ProxyForward.plain
    [base,ProxyForward.plain,derived,fn functionProto "" 0]

def Creator.fieldValue : Creator → List V → Option V
  | .plain,[x] => some x
  | .bound _,[x,y] => CallbackScripts.add x y
  | _,_ => none

def baseBuild (kind : Creator) : BoundForward.Build State := fun h i args newTarget => do
  guard (i = kind.unbound)
  let (.normal (.object proto),h) ← readThrough (key "prototype") (.object newTarget)
    inert h newTarget | none
  match kind with
  | .array =>
    let arr ← Arrays.construct (some proto) args
    let (id,t) := h.allocate arr
    return (.normal id,{t with extra := {t.extra with arrays := id::t.extra.arrays}})
  | _ =>
    let val ← kind.fieldValue args
    let (id,t) := h.allocate {prototype := some proto}
    let stored ← strictSet inert t id (key kind.slot) val (.object id) t.nodes.length
    return stored.map (fun _ => id)

def initialArg (a : Nat) : BoundForward.Binding :=
  ⟨baseId,.primitive .null,[num a]⟩

def build (kind : Creator) : BoundForward.Build State := fun h i args newTarget => do
  guard (i = targetId)
  match kind with
  | .bound a => (initialArg a).construct targetId .ordinary (baseBuild kind) h args newTarget
  | _ => baseBuild kind h i args newTarget

theorem bound_ordinary (a : Nat) (h : Memory) (args : List V) :
    build (.bound a) h targetId args targetId =
      baseBuild (.bound a) h baseId (num a::args) baseId :=
  BoundForward.self (initialArg a) targetId .ordinary .ordinary (baseBuild (.bound a)) h args

theorem bound_foreign (a : Nat) (h : Memory) (args : List V) {id} (ne : id ≠ targetId) :
    build (.bound a) h targetId args id = baseBuild (.bound a) h baseId (num a::args) id :=
  BoundForward.foreign (initialArg a) .ordinary .ordinary (baseBuild (.bound a)) h args ne

def seeMark : Calls State := fun fn self args h =>
  if fn = getterId ∧ args = [] ∧ (match self with | .object _ => true | _ => false) = true
  then (.normal (flag true),h)
  else (.typeError,h)

def ancestry : HasInstance.Ops State where
  callable := active
  target _ _ := none
  delegate _ _ _ := none
  prototype h i := readThrough (key "prototype") (.object i) inert h i
  walk h i p := HasInstance.follow
    (fun u j => (u.node j).map fun o => (.normal o.prototype,u)) p h.nodes.length h i

def instanceCheck (h : Memory) (ctor id : ObjectId) : Option Unit := do
  let (.normal true,_) ← HasInstance.run ancestry h (.object ctor) (.object id) | none
  return ()

theorem instance_checked {h ctor id} (ok : instanceCheck h ctor id = some ()) :
    ∃ t, HasInstance.ResultOf ancestry h (.object ctor) (.object id) (.normal true,t) := by
  obtain ⟨⟨tag,t⟩,checked,rest⟩ := unpack ok
  cases tag with
  | normal flag =>
    cases flag with
    | false => cases rest
    | true => exact ⟨t,HasInstance.run_iff.mp checked⟩
  | _ => cases rest

def observeFirst (kind : Creator) (h : Memory) (id count : Nat) : Option (List V) := do
  match kind with
  | .array =>
    guard (h.extra.arrays.contains id)
    dense h id count
  | _ =>
    instanceCheck h kind.unbound id
    return [← readV h id (key kind.slot)]

def observeSecond (kind : Creator) (h : Memory) (id : ObjectId) : Option (List V) := do
  if let .array := kind then guard (h.extra.arrays.contains id)
  instanceCheck h otherId id
  let items ← match kind with
    | .array => some []
    | _ => do return [← readV h id (key kind.slot)]
  let (.normal (.primitive (.flag true)),_) ← Objects.get seeMark h id (key kind.mark)
    (.object id) h.nodes.length | none
  return items

def firstTarget : Creator → ObjectId
  | .bound _ => targetId
  | _ => outerId

def creation (kind : Creator) (h : Memory) (first reflected : List Nat) (count : Nat) :
    Option (List V) := do
  let m := directBuild (build kind)
  let target := firstTarget kind
  let (.normal id,t) ← Forward.construct m 3 h target (first.map num) target | none
  let prior ← observeFirst kind t id count
  let (arr,u) ← place t (reflected.map num)
  let (.normal (.object second),endHeap) ← Reflection.Construct.run active
    (ArrayCallback.Dense.base inert) reflected.length (Forward.construct m 3)
    u (.object outerId) (.object arr) (some (.object otherId)) | none
  return prior ++ (← observeSecond kind endHeap second)
end JsProof.Test262.ProxyDelegate
