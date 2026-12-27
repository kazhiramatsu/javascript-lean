import Test262ObjectTagHooks

/-!
Allocate the identities and internal slots visible to the tag algorithm.
Only empty dynamic function source and an empty promise executor are
admitted. A generator call creates a suspended instance. No user body
or iterator is advanced.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ObjectTag
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (Brand)
open ObjectLineage (globalId objectParent functionParent)
open Tagging (Slots tagKey)
def fresh (h : World) (n : Native) :=
  allocate h {prototype := some n.prototype} (.native n)

def lambda (h : World) (kind : Lambda) : V × World :=
  let i := h.nodes.length
  let blank := ObjectBox.functionObject 0
  match kind with
  | .ordinary =>
    let fn := blank.put (key "prototype") (.data (.object (i+1)) true false false)
    let (v,t) := allocate h fn (.lambda kind)
    (v,(allocate t (ordinary.put (key "constructor") (methodLink i))).2)
  | .generator =>
    let fn := ({blank with prototype := some generatorBase} : Object).put (key "prototype")
      (.data (.object (i+1)) true false false)
    let (v,t) := allocate h fn (.lambda kind)
    (v,(allocate t {prototype := some generatorInstance}).2)
  | .asyncFn => allocate h {blank with prototype := some asyncBase} (.lambda kind)
  | .arrow => allocate h blank (.lambda kind)
  | .parameter _ => allocate h (ObjectBox.functionObject 1) (.lambda kind)

def emptyPromise (h : World) (fn : ObjectId) : Option (V × World) := do
  guard (decide (shape h fn = .lambda .ordinary))
  let promise := h.nodes.length
  let (v,t) := fresh h .promise
  let (accept,t) := allocate t (ObjectBox.functionObject 1) .action
  let (reject,t) := allocate t (ObjectBox.functionObject 1) .action
  let t := record t (.callback fn .undef [accept,reject])
  return (v,record t (.executor fn promise))

def primitive (n : Native) (input : Option V) : Option V :=
  match n,input with
  | .boolean,none => some (flag false)
  | .boolean,some (.primitive (.flag b)) => some (flag b)
  | .number,none => some (num 0)
  | .number,some (.primitive (.number n)) => some (.primitive (.number n))
  | .string,none => some (str "")
  | .string,some (.primitive (.text s)) => some (.primitive (.text s))
  | _,_ => none

def construct (h : World) (newTarget : Bool) (n : Native) (input : Option V) :
    Option (V × World) := do
  match n with
  | .object => objectCall h (if newTarget then .construct else .call) (input.getD .undef)
  | .boolean | .number | .string =>
    let v ← primitive n input
    if newTarget then return ← objectCall h .valueOf v
    return (v,h)
  | .symbol =>
    guard (!newTarget)
    match input with
    | none | some (.primitive (.text _)) =>
      return (.symbol h.extra.nextSymbol,
        {h with extra := {h.extra with nextSymbol := h.extra.nextSymbol+1}})
    | _ => none
  | .bigint =>
    guard (!newTarget)
    match input with
    | some (.primitive (.big z)) => return (.primitive (.big z),h)
    | some v => guard (decide (v = num 0)); return (.primitive (.big 0),h)
    | none => none
  | .array | .regexp | .error => guard input.isNone; return fresh h n
  | .function => guard input.isNone; return lambda h .ordinary
  | .date => guard (newTarget && decide (input = some (num 0))); return fresh h n
  | .map | .set | .weakMap | .weakSet =>
    guard (newTarget && input.isNone)
    return fresh h n
  | .promise =>
    guard newTarget
    let some (.object fn) := input | none
    emptyPromise h fn

def generator (h : World) (x : String) : Option (V × World) := do
  let .object i ← lookup h x | none
  guard (decide (shape h i = .lambda .generator))
  let (.normal (.object proto),t) ← Objects.get call h i (key "prototype") (.object i)
    h.nodes.length | none
  return allocate (record t (.callback i .undef [])) {prototype := some proto}

def iteratorMethod : Shape → Option (ObjectId × ObjectId)
  | .native .array => some (71,60)
  | .native .string => some (72,61)
  | .native .map => some (73,62)
  | .native .set => some (74,63)
  | _ => none

def iterate (h : World) (v : V) : Option (V × World) := do
  let (.object id,t) ← objectCall h .valueOf v | none
  let (method,proto) ← iteratorMethod (shape t id)
  let (.normal (.object fn),u) ← Objects.get call t id iteratorKey v t.nodes.length | none
  guard (fn == method)
  return allocate (record u (.callback fn v [])) {prototype := some proto}

def attrs : Objects.Properties.Hooks State := ⟨call,callable⟩

def spec (config : Option Bool) (getter : Bool) (v : V) : Object :=
  let o := match config with
    | none => ordinary
    | some b => ordinary.put (key "configurable") (.fresh (flag b))
  o.put (key (if getter then "get" else "value")) (.fresh v)

def install (h : World) (target : ObjectId) (config : Option Bool) (getter : Bool) (v : V) :
    Option World := do
  guard (decide (link h target = .ordinary))
  let (attrsObject,u) := allocate h (spec config getter v)
  let (.normal (.object changed),t) ← Objects.Properties.defineProperty .object attrs u u.nodes.length
    (.object target) tagKey attrsObject | none
  guard (decide (changed = target))
  return t

def poisoned (h : World) : Option (V × World) := do
  let id := h.nodes.length
  let (_,t) := allocate h ordinary
  let (fn,u) := closure t (.getter .fail)
  return (.object id,← install u id none true (.object fn))
end JsProof.Test262.ObjectTag
