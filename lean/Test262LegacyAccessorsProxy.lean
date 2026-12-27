import Test262LegacyAccessorsRealm

/-!
Two paths through a proxy are distinguished. Resolving the inherited
method is an ordinary [[Get]] forwarded by an absent get trap. The
method itself may later dispatch [[GetOwnProperty]], [[GetPrototypeOf]]
or [[DefineOwnProperty]] and raise a Test262Error in its own trap.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.LegacyAccessors
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Legacy (Method Side)
open ObjectLineage (globalId objectParent functionParent)
open ObjectBox (Brand)

def keyValue : Key → V
  | .string s => .primitive (.text s)
  | .symbol i => .symbol i

def maybeField (o : Object) (k : Key) : Option V → Object
  | none => o
  | some v => o.put k (.fresh v)

def fromDescriptor (d : Objects.Properties.Fields) : Object :=
  let o := maybeField ordinary (key "value") d.value
  let o := maybeField o (key "writable") (d.writable.map flag)
  let o := maybeField o (key "get") (d.getter.map DescriptorScripts.methodValue)
  let o := maybeField o (key "set") (d.setter.map DescriptorScripts.methodValue)
  let o := maybeField o (key "enumerable") (d.enumerable.map flag)
  maybeField o (key "configurable") (d.configurable.map flag)

def choose (h : World) (handler : ObjectId) (name : String) : Outcome State (Option ObjectId) :=
  match Objects.get call h handler (key name) (.object handler) h.nodes.length with
  | some (.normal (.primitive .undef),t) | some (.normal (.primitive .null),t) => (.normal none,t)
  | some (.normal (.object fn),t) =>
    if callable t fn then (.normal (some fn),t) else (.typeError,t)
  | some (.normal _,t) | some (.typeError,t) => (.typeError,t)
  | some (.throwValue v,t) => (.throwValue v,t)
  | none => unsupported h

def lookupTrap (h : World) (owner : ObjectId) : Proxies.Method → Outcome State (Option ObjectId)
  | .read => choose h owner "get"
  | .own => choose h owner Trap.own.name
  | .define => choose h owner Trap.define.name
  | _ => unsupported h

def ownTrap (h : World) (fn handler target : ObjectId) (k : Key) :
    Outcome State Proxies.Report :=
  match call fn (.object handler) [.object target,keyValue k] h with
  | (.throwValue e,t) => (.throwValue e,t)
  | (.typeError,t) => (.typeError,t)
  | (.normal _,t) => unsupported t

def defineTrap (h : World) (fn owner target : ObjectId) (k : Key)
    (fields : Objects.Properties.Fields) : Option Response := do
  let (attrs,t) := allocate h (fromDescriptor fields)
  invoke fn (.object owner) [.object target,keyValue k,attrs] t

def traps : Legacy.Traps State where
  base := {Proxies.inert with link := link, lookup := lookupTrap, own := ownTrap}
  chooseParent := fun h handler => choose h handler Trap.parent.name
  parent := fun h fn owner target => invoke fn (.object owner) [.object target] h
  define := defineTrap

def selected (h : World) (i : ObjectId) (m : Method) : Nat → Option Method
  | 0 => none
  | n+1 => do
    match link h i with
    | .ordinary =>
      let o ← h.node i
      match o.own (key m.name) with
      | some (.data (.object id) ..) => asMethod id
      | some _ => none
      | none => selected h (← o.prototype) m n
    | .live target owner =>
      -- The reader creates ordinary handlers without a get property.
      -- No getter or user code may run while resolving this method.
      guard (decide (link h target = .ordinary))
      let handler ← h.node owner
      guard (decide (handler.prototype = objectParent) && (handler.own (key "get")).isNone)
      let parent ← h.node Brand.ordinary.prototype
      guard ((parent.own (key "get")).isNone)
      selected h target m n
    | .revoked => none

def Callee.resolve (h : World) : Callee → Option (Method × V)
  | .member x m => do
    let .object id ← bindingValue h x | none
    let actual ← selected h id m h.nodes.length
    return (actual,.object id)
  | .explicit x v => do
    let .object id ← bindingValue h x | none
    let m ← asMethod id
    let o ← h.node id
    guard ((o.own (key "call")).isNone && decide (o.prototype = functionParent))
    return (m,v)
end JsProof.Test262.LegacyAccessors
