import Test262ProxyCallTerms

/-!
Ordinary data objects and argument arrays share one heap. Proxy, handler
and function identities are opaque to ordinary reads. Identity zero stands
for the unmodified Object.prototype, whose slots cannot be inspected.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ProxyCall
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
abbrev Env := List (String × V)

def lookup : Env → String → Option V
  | [],_ => none
  | (k,v)::rest,x => if k == x then some v else lookup rest x

def bind (env : Env) (x : String) (v : V) : Option Env := do
  guard (lookup env x).isNone
  return ((x,v)::env)

def change : Env → String → V → Option Env
  | [],_,_ => none
  | (k,z)::rest,x,v => do
    if k == x then return ((k,v)::rest)
    return (k,z)::(← change rest x v)

def arrayObject (size : Nat) (xs : List V) : Object :=
  let init : Object := {prototype := some 0}
  let start := init.put (key "length") (.data (num size) true false false)
  (xs.foldl (fun (acc : Object × Nat) v =>
    (acc.1.put (indexKey acc.2) (.fresh v),acc.2+1)) (start,0)).1

def dataObject : Object := {prototype := some 0}

structure StoreState where
  heap : Store := ⟨[{}],()⟩
  vars : Env := []
  cells : List String := []
  functions : List (ObjectId × ProxyOrigin.FunctionBody) := []
  arrays : List ObjectId := []
  symbols : Nat := 0
  proxy : ObjectId := 0
  handler : ObjectId := 0
  target : ObjectId := 0
  deriving Repr

namespace StoreState
def idOf (s : StoreState) (x : String) : Option ObjectId := do
  let .object i ← lookup s.vars x | none
  return i

def fn (s : StoreState) (i : ObjectId) : Option ProxyOrigin.FunctionBody :=
  (s.functions.find? (fun entry => entry.1 == i)).map Prod.snd

def data (s : StoreState) (i : ObjectId) : Option Object := do
  guard (i != 0 && i != s.proxy && i != s.handler && (s.fn i).isNone)
  s.heap.node i

def ordinary (s : StoreState) (i : ObjectId) : Option Object := do
  guard (!s.arrays.contains i)
  s.data i

def replace (s : StoreState) (i : ObjectId) (obj : Object) : StoreState :=
  {s with heap := s.heap.setNode i obj}

def fresh (s : StoreState) (obj : Object) : ObjectId × StoreState :=
  let (i,h) := s.heap.allocate obj
  (i,{s with heap := h})

def array (s : StoreState) (size : Nat) (xs : List V) : ObjectId × StoreState :=
  let (i,t) := s.fresh (arrayObject size xs)
  (i,{t with arrays := i::t.arrays})

def dense (s : StoreState) (vs : List V) : ObjectId × StoreState := s.array vs.length vs

def declare (s : StoreState) (x : String) (v : V) : Option StoreState := do
  let env ← bind s.vars x v
  return {s with vars := env}

def assign (s : StoreState) (x : String) (v : V) : Option StoreState := do
  guard (s.cells.contains x)
  let env ← change s.vars x v
  return {s with vars := env}

def reserve : StoreState → List String → Option StoreState
  | s,[] => some s
  | s,x::xs => do
    let s ← s.declare x .undef
    reserve {s with cells := x::s.cells} xs

-- Object literal values in this profile must be primitive. Symbols
-- are obtained via separate declarations, each with a fresh identity.
def initial (s : StoreState) : Intro → Option StoreState
  | .cells xs => s.reserve xs
  | .scalar x v => s.declare x v
  | .symbol x => do
    let t ← s.declare x (.symbol s.symbols)
    return {t with symbols := s.symbols+1}
  | .fresh x spec => do
    let (i,t) := s.fresh spec.start
    let t ← t.declare x (.object i)
    match spec with
    | .callable body => return {t with functions := (i,body)::t.functions}
    | .ordinary _ ps =>
      guard (ps.all fun entry => match entry.2 with | .primitive _ => true | _ => false)
      return t
  | .array x len vs => do
    guard (vs.length ≤ len)
    let (i,t) := s.array len vs
    t.declare x (.object i)
  | .child x base => do
    let p ← s.idOf base
    guard (p == s.proxy || (s.data p).isSome)
    let (i,t) := s.fresh {prototype := some p}
    t.declare x (.object i)
  | .writeSymbol x tag v => do
    -- Before the Proxy is created an own literal target may receive
    -- a symbol-keyed data property on the pristine prototype chain.
    guard (s.proxy == 0)
    let i ← s.idOf x
    let obj ← s.ordinary i
    guard (obj.prototype == some 0 && obj.extensible)
    let .symbol a ← lookup s.vars tag | none
    return s.replace i (obj.put (.symbol a) (.fresh v))

def prepare : StoreState → List Intro → Option StoreState
  | s,[] => some s
  | s,i::is => do prepare (← s.initial i) is
end StoreState

structure World where
  active : Trap
  store : StoreState
  deriving Repr

def Setup.start (setup : Setup) (helper : Bool) : Option World := do
  guard (setup.trap.wrapped == helper)
  let s ← StoreState.prepare {} setup.before
  let target ← s.idOf setup.target
  guard ((s.ordinary target).isSome || (s.fn target).isSome)
  let (handler,s) := s.fresh {}
  let s ← s.declare setup.registration (.object handler)
  guard ((← s.idOf setup.handler) == handler)
  let (proxy,s) := s.fresh {}
  let s ← s.declare setup.proxy (.object proxy)
  return ⟨setup.trap,{s with proxy,handler,target}⟩
end JsProof.Test262.ProxyCall
