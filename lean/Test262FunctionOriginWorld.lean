import Test262FunctionOriginDynamic

/-!
All declarations occupy distinct names. A wrapper contains a chain to
its named root and reads the prototype at construction time. Each new
realm receives a fresh id. The two accessible functions are disjoint.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.FunctionOrigin
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
inductive Role where
  | realm (id : RealmId)
  | reserve
  | actor (home : RealmId) (replacement : Option Literal)
  | wrapper (c : Chain)
  | generatorCtor (creator : RealmId)
  | captured (x : Link)
  | factory (f : Factory)
  | product (parent : Link)
  | iterator (g : Iterator)
  deriving Repr

abbrev Bindings := List (String × Role)

structure World where
  count : Nat := 0
  env : Bindings := []
  counters : Counters := []
  deriving Repr

def lookupName (x : String) : Bindings → Option Role
  | [] => none
  | (n,q)::es => if x = n then some q else lookupName x es

def World.get (h : World) (x : String) := lookupName x h.env

def World.put (h : World) (x : String) (q : Role) :=
  { h with env := (x,q)::h.env }

def World.realm (h : World) (x : String) : Option RealmId := do
  let .realm i ← h.get x | none
  return i

def World.factory (h : World) (x : String) : Option Factory := do
  let .factory f ← h.get x | none
  return f

def World.chain (h : World) (x : String) : Option Chain := do
  match ← h.get x with
  | .actor r _ => return .root x r
  | .wrapper c => return c
  | _ => none

def World.newTarget (h : World) (x : String) : Option (Chain × Option Literal) := do
  let c ← h.chain x
  let .actor r v ← h.get c.name | none
  guard (r == c.realm)
  return (c,v)

def World.constructorRef (h : World) : Reference → Option (RealmId × Brand)
  | .global r k => do return (← h.realm r,k)
  | .alias x => do
    let .generatorCtor i ← h.get x | none
    return (i,.generatorFunction)

def World.expected (h : World) : Expected → Option Link
  | .captured x => do
    let .captured id ← h.get x | none
    return id
  | .prototype ref => do
    if let some (r,k) := h.constructorRef ref then return .intrinsic r k
    let .alias x := ref | none
    match ← h.get x with
    | .actor r none => return .allocated x r .object
    | .factory f =>
      guard f.replaced.isNone
      return f.prototype x
    | _ => none

def World.parent (h : World) (x : String) (own : Bool) : Option Link := do
  if own then
    let f ← h.factory x
    return ← f.parentOfPrototype
  match ← h.get x with
  | .factory f => return f.parent
  | .product p => return p
  | .iterator g => return g.parent
  | _ => none

def construct (r : RealmId) (c : Chain) (v : Option Literal) (body : Body) :
    Brand → Option Role
  | .function => some (.factory (compiled .ordinary r c v body))
  | .generatorFunction => some (.factory (compiled .generator r c v body))
  | .generator => none
  | b => match body with
    | .empty => some (.product (c.choose v b))
    | .increment => none

def World.reflect (h : World) (target : Reference) (body : Body) (actor : String) :
    Option Role := do
  let (r,k) ← h.constructorRef target
  let (c,v) ← h.newTarget actor
  construct r c v body k

def World.invoked (h : World) (x : String) : Option Role := do
  let f ← h.factory x
  return .iterator (← f.call x)

def World.produce (h : World) : Recipe → Option Role
  | .reserve => some .reserve
  | .realm => some (.realm (h.count+1))
  | .actor x => do return .actor (← h.realm x) none
  | .wrap w provider base => do
    let r ← h.realm provider
    let c ← h.chain base
    return .wrapper (c.wrap w r)
  | .generator x => do return .factory (evaluated (← h.realm x))
  | .generatorCtor x => do return .generatorCtor (← h.realm x)
  | .generatorProto x => do return .captured (.intrinsic (← h.realm x) .generator)
  | .capture x => do return .captured (← h.parent x true)
  | .reflect target code actor => h.reflect target code actor
  | .invoke x => h.invoked x

def Recipe.next (count : Nat) : Recipe → Nat
  | .realm => count+1
  | _ => count

def World.declare (h : World) (x : String) (recipe : Recipe) : Option World := do
  guard (h.get x).isNone
  let result ← h.produce recipe
  return {h.put x result with count := recipe.next h.count}

def World.replace (h : World) (x : String) (v : Literal) : Option World := do
  match ← h.get x with
  | .actor r _ => return h.put x (.actor r (some v))
  | .factory f => return h.put x (.factory {f with replaced := some v})
  | _ => none

def World.begin (h : World) (x : String) : Option World := do
  let r ← h.realm x
  return {h with counters := (r,0)::h.counters}

def World.invoke (h : World) (x f : String) : Option World := do
  let .reserve ← h.get x | none
  return h.put x (← h.invoked f)

def World.resume (h : World) (x : String) : Option World := do
  let .iterator it ← h.get x | none
  let (g,counters) ← it.advance h.counters
  return {h.put x (.iterator g) with counters}

def World.instance (h : World) (x : String) (fresh : Bool) :
    Option (Link × Counters) := do
  if fresh then return ← (← h.factory x).construct x h.counters
  return (← h.parent x false,h.counters)
end JsProof.Test262.FunctionOrigin
