import Test262FunctionInstanceRealm

/-! Empty functions expose a fresh prototype. The descriptor example
instead obtains an accessor function, initially without an own
prototype. Installing its throwing accessor uses DefineProperty and
ordinary reads from the descriptor object. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.FunctionInstance
open Objects
open FunctionGate (proto methodId Literal)
open DescriptorScripts (root prototypeKey)
open BoundInvocation (key)

inductive Seed where
  | factory | accessor (name : Values.Text) | proxy
  | child (parent : Option String)
  | create (fn : String)
  | bind (fn : String)
  deriving Repr, Lean.ToExpr

inductive Instruction where
  | declare (name : String) (seed : Seed)
  | update (fn : String) (v : Literal)
  | poison (fn : String)
  deriving Repr, Lean.ToExpr

def register (h : Store) (i : ObjectId) (r : Role) : Store :=
  {h with extra := {h.extra with roles := (i,r) :: h.extra.roles}}

def fresh (h : Store) (r : Role) (obj : Object := {prototype := some proto}) :
    ObjectId × Store :=
  let (i,t) := h.allocate obj
  (i,register t i r)

def factory (h : Store) : ObjectId × Store :=
  let (p,t) := h.allocate {prototype := some root}
  fresh t .factory (FunctionGate.functionWith p true)

def literal (h : Store) : Literal → V × Store
  | .scalar v => (.primitive v,h)
  | .object =>
    let (i,t) := h.allocate {prototype := some root}
    (.object i,t)
  | .symbol => (.symbol h.extra.symbols,
      {h with extra := {h.extra with symbols := h.extra.symbols + 1}})

def getter (h : Store) (k : Key) : Option (ObjectId × Store) := do
  let (fn,t) := fresh h .getter
  let (id,u) := t.allocate {prototype := some root, properties := [(k,.accessor (some fn) none true true)]}
  let .accessor (some result) _ _ _ ← (← u.node id).own k | none
  return (result,u)

def throwingProxy (h : Store) : ObjectId × Store :=
  let (obj,t) := h.allocate {prototype := some root}
  let (fn,u) := fresh t .trap
  let (handler,a) := u.allocate {prototype := some root, properties := [(key "getPrototypeOf",.fresh (.object fn))]}
  let (proxy,b) := a.allocate {}
  (proxy,{b with extra := {b.extra with proxies := (proxy,⟨obj,handler⟩) :: b.extra.proxies}})

def lookup (h : Store) (x : String) : Option ObjectId := h.extra.names.lookup x

def allocate (h : Store) : Seed → Option (ObjectId × Store)
  | .factory => some (factory h)
  | .accessor name => getter h (.string name)
  | .proxy => some (throwingProxy h)
  | .child parent => do
    let p ← match parent with
      | none => some none
      | some x => (lookup h x).map some
    return h.allocate {prototype := p}
  | .create name => do
    let i ← lookup h name
    let some .factory := role h i | none
    let (.normal v,t) ← read h i prototypeKey | none
    let parent := match v with
      | .object j => j
      | _ => root
    return t.allocate {prototype := some parent}
  | .bind name => do
    let i ← lookup h name
    match role h i with
    | some .factory | some .getter =>
      let t ← resolves h i (key "bind") (methodId .bind)
      let parent := (← t.node i).prototype
      return fresh t (.wrapper i) {prototype := parent}
    | _ => none

def hooks : Objects.Properties.Hooks Extra := ⟨invoke,callable⟩

def defineThrowing (h : Store) (i : ObjectId) : Option Store := do
  let some .getter := role h i | none
  let (fn,t) := fresh h .poison
  let (d,u) := t.allocate {prototype := some root,properties := [(key "get",.fresh (.object fn))]}
  let (.normal (.object j),s) ← Objects.Properties.defineProperty .object hooks u
    u.nodes.length (.object i) prototypeKey (.object d) | none
  guard (i == j)
  return s

def write (h : Store) (i : ObjectId) (v : V) : Option Store := do
  let (.normal true,t) ← Objects.set invoke h i prototypeKey v (.object i) h.nodes.length | none
  return t

theorem write_iff {h t : Store} {i : ObjectId} {v : V} :
    write h i v = some t ↔
      Objects.Set invoke h i prototypeKey v (.object i) h.nodes.length (.normal true,t) := by
  rw [Objects.set_iff]
  constructor
  · intro ok
    obtain ⟨⟨r,_⟩,done,rest⟩ := Assign.bind_some_iff.mp ok
    cases r with
    | normal flag => cases flag <;> cases rest; exact done
    | _ => cases rest
  · intro ok
    rw [write,ok]
    rfl

def prepare (h : Store) : Instruction → Option Store
  | .declare name seed => do
    let (i,t) ← allocate h seed
    return {t with extra := {t.extra with names := (name,i) :: t.extra.names}}
  | .update fn v => do
    let i ← lookup h fn
    let some .factory := role h i | none
    let (val,t) := literal h v
    write t i val
  | .poison fn => do defineThrowing h (← lookup h fn)

end JsProof.Test262.FunctionInstance
