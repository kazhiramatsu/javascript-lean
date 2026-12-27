import Test262ProxyPrototypeSyntax

/-!
Ordinary identities, the prototype graph and non-revocable proxy links
live in one store. No read of an unmodeled prototype or handler field is
admitted. Reassigning a global leaves the old object and its wrappers live.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ProxyPrototype
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ProxyCall (Env bind change dataObject arrayObject)

def objectProto := 0
def arrayProto := 1
def numberProto := 2
def regexProto := 3

structure Link where
  target : ObjectId
  handler : ObjectId
  deriving Repr

structure World where
  heap : Store := ⟨[{},dataObject,dataObject,dataObject],()⟩
  vars : Env := []
  symbols : Nat := 0
  actors : List (ObjectId × ObjectId) := []
  links : List (ObjectId × Link) := []
  handlers : List (ObjectId × Handler) := []
  arrays : List (ObjectId × List V) := []
  deriving Repr

def find {α} (i : ObjectId) : List (ObjectId × α) → Option α
  | [] => none
  | (j,v)::xs => if j == i then some v else find i xs

def asProto : V → Option (Option ObjectId)
  | .object i => some (some i)
  | .primitive .null => some none
  | _ => none

def fromProto : Option ObjectId → V
  | none => .primitive .null
  | some i => .object i

namespace World

def fresh (s : World) (spec : Object) : ObjectId × World :=
  let (i,h) := s.heap.allocate spec
  (i,{s with heap := h})

def object (s : World) (spec : Object) : V × World :=
  let (i,t) := s.fresh spec
  (.object i,t)

def link (s : World) (i : ObjectId) := find i s.links

def ordinary (s : World) (i : ObjectId) : Option Object := do
  guard ((s.link i).isNone && (find i s.handlers).isNone && (find i s.actors).isNone)
  s.heap.node i

def own (s : World) (i : ObjectId) (k : Key) : Option V := do
  guard (i > regexProto)
  let o ← s.ordinary i
  let .data v .. ← o.own k | none
  return v

def permitted (s : World) : Option ObjectId → Bool
  | none => true
  | some i => (s.ordinary i).isSome

def subject (s : World) (i : ObjectId) : Bool :=
  (s.link i).isSome || (s.ordinary i).isSome

def declare (s : World) (x : String) (v : V) : Option World := do
  let vars ← bind s.vars x v
  return {s with vars}

def assign (s : World) (x : String) (v : V) : Option World := do
  let vars ← change s.vars x v
  return {s with vars}

def reserve : World → List String → Option World
  | s,[] => some s
  | s,x::xs => do reserve (← s.declare x .undef) xs

def defineFunction (s : World) (x : String) : Option World := do
  let (proto,t) := s.fresh dataObject
  let (fn,t) := t.fresh {}
  let t ← t.declare x (.object fn)
  return {t with actors := (fn,proto)::s.actors}

def resolve (s : World) (env : Env) (x : String) : Option V :=
  match ProxyCall.lookup env x with
  | some v => some v
  | none => ProxyCall.lookup s.vars x

def idOf (s : World) (env : Env) (x : String) : Option ObjectId := do
  let .object i ← s.resolve env x | none
  return i

def prototypeOf (s : World) (env : Env) : String → Option ObjectId
  | "Object" => some objectProto
  | "Array" => some arrayProto
  | "Number" => some numberProto
  | "RegExp" => some regexProto
  | x => do find (← s.idOf env x) s.actors

def emptyArray (s : World) : V × World :=
  let (i,t) := s.fresh {arrayObject 0 [] with prototype := some arrayProto}
  (.object i,{t with arrays := (i,[])::s.arrays})

def push (s : World) (i : ObjectId) (units : Text) : Option World := do
  let o ← s.ordinary i
  guard (o.extensible && o.prototype == some arrayProto)
  let xs ← find i s.arrays
  let next := xs ++ [.primitive (.text units)]
  let obj := {arrayObject next.length next with prototype := some arrayProto}
  return {s with heap := s.heap.setNode i obj, arrays := (i,next)::s.arrays}

def register (s : World) (handler : Handler) : ObjectId × World :=
  let (i,t) := s.fresh {}
  (i,{t with handlers := (i,handler)::s.handlers})

def handler (s : World) : Registration → Option (ObjectId × World)
  | .fresh h => some (s.register h)
  | .existing x => do
    let i ← s.idOf [] x
    let _ ← find i s.handlers
    return (i,s)

def wrap (s : World) (target : V) (registration : Registration) : Option (V × World) := do
  let .object target := target | none
  guard (s.subject target)
  let (handler,t) ← s.handler registration
  let (i,t) := t.fresh {}
  return (.object i,{t with links := (i,⟨target,handler⟩)::s.links})

def evalLeaf (s : World) (env : Env) : Leaf → Option (V × World)
  | .value v => some (v,s)
  | .varRef x => do return (← s.resolve env x,s)
  | .prototype x => do return (.object (← s.prototypeOf env x),s)
  | .plain => some (s.object dataObject)
  | .array => some s.emptyArray
  | .symbol => some (.symbol s.symbols,{s with symbols := s.symbols+1})
  | .regex =>
    let obj : Object := {prototype := some regexProto}
    some (s.object (obj.put (key "lastIndex") (.data (num 0) true false false)))

def primary (s : World) (env : Env) : Primary → Option (V × World)
  | .atom a => s.evalLeaf env a
  | .literal k leaf => do
    let (v,t) ← s.evalLeaf env leaf
    return t.object (dataObject.put (key k) (.fresh v))
  | .field x k => do
    let i ← s.idOf env x
    return (← s.own i k,s)

def term (s : World) (env : Env) : Term → Option (V × World)
  | .simple p => s.primary env p
  | .create p => do
    let (v,t) ← s.primary env p
    let proto ← asProto v
    guard (t.permitted proto)
    return t.object {prototype := proto}

end World
end JsProof.Test262.ProxyPrototype
