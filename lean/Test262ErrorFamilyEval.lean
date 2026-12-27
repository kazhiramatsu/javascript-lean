import Test262ErrorFamilyRealm

/-!
The message conversion fragment is total and effect free. An undefined
argument skips the own descriptor, even when the prototype has a custom
message. The constructor receives the original newTarget through super.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ErrorFamily
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open GeneratorMeta (hidden)

def errorObject (p : ObjectId) (m : Message) : Object :=
  { prototype := some p, properties := match m.value with
    | none => []
    | some t => [hidden "message" (.primitive (.text t)) true] }

def World.build (h : World) (p : ObjectId) (m : Message) : V × World :=
  let (i,t) := h.fresh .instanceData (errorObject p m)
  (.object i,t)

-- The only newTargets here have immutable object-valued prototype slots.
def World.target (h : World) (i : ObjectId) (construct : Bool) : Option Family := do
  match h.role i with
  | .base f => return f
  | .derived f =>
    guard construct
    let o ← h.heap.node i
    guard (o.prototype == some f.ctor)
    return f
  | _ => none

def World.invoke (h : World) (x : String) (construct : Bool) (m : Message) :
    Option (V × World) := do
  let .object i ← h.read x | none
  let _ ← h.target i construct
  let p ← h.proto i
  return h.build p m

def World.owns (h : World) (i : ObjectId) (k : Text) : Option Bool := do
  let o ← h.heap.node i
  let .instanceData := h.role i | none
  guard (k == GeneratorMeta.ascii "message" || k == GeneratorMeta.ascii "name")
  return (o.own (.string k)).isSome

-- The helper constructs an empty ordinary function with the tested
-- function as newTarget. It does not call the tested function.
def World.testCtor (h : World) (i : ObjectId) : Option Bool := do
  guard (h.helpers == .ctor)
  guard (h.role i).constructible
  let _ ← h.proto i
  match Constructors.reflectConstructGate .ordinary .ordinary with
  | .proceed => return true
  | _ => none

def World.objectString (h : World) (i : ObjectId) : V :=
  if (h.role i).hasData then str "[object Error]"
  else if (h.role i).callable then str "[object Function]"
  else str "[object Object]"

def World.inspect (h : World) (test : Test) (v : V) : Option V := do
  match test with
  | .negate => return flag (!GeneratorMeta.truth v)
  | other =>
    let .object i := v | none
    match other with
    | .kind => return str (if (h.role i).callable then "function" else "object")
    | .tag => return h.objectString i
    | .parent =>
      let o ← h.heap.node i
      return (o.prototype.map Objects.Value.object).getD (.primitive .null)
    | .ctor => return flag (← h.testCtor i)
    | _ => none

def Term.eval (h : World) : Term → Option (V × World)
  | .datum d => some (.primitive d,h)
  | .ref x => do return (← h.read x,h)
  | .make construct x m => h.invoke x construct m
  | .field e x => do
    let (.object i,t) ← e.eval h | none
    return (← t.data i (key x),t)
  | .inspect test e => do
    let (v,t) ← e.eval h
    return (← t.inspect test v,t)
  | .owns e k => do
    let (.object i,t) ← e.eval h | none
    return (flag (← t.owns i k),t)
  | .ancestor a b => do
    let (.object i,t) ← a.eval h | none
    let (.object j,u) ← b.eval t | none
    return (flag (← GeneratorMeta.ancestor u.heap i j 12),u)
end JsProof.Test262.ErrorFamily
