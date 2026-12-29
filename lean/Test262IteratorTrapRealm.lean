import ObjectIteratorProxyGuard
import ObjectIteratorAppend
import Test262IteratorLazy

/-! Two distinct proxies share one array log. Looking up a method
on the outer handler is itself a proxy read. The inner handler
returns a freshly allocated closure for that method. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.IteratorTrap
open Objects
open IteratorTrace (Memory Cell root arrayProto)
open IteratorShape (ordinaryFunction)
open GeneratorMeta (key)
open IteratorInputs (userNext)

structure Observer where
  log : ObjectId
  dummy : ObjectId
  factory : ObjectId
  handler : ObjectId
  outer : ObjectId

structure Graph where
  relay : Observer
  target : ObjectId
  proxy : ObjectId

def getKey := key "get"

def observe (h : Memory) : Observer × Memory :=
  let (log,h) := h.allocate (Arrays.build (some arrayProto) 0 [])
  let (dummy,h) := h.allocate {prototype := some root}
  let (fn,h) := h.allocate ordinaryFunction
  let (handler,h) := h.allocate {prototype := some root, properties := [(getKey,.fresh (.object fn))]}
  let (outer,h) := h.allocate {}
  (⟨log,dummy,fn,handler,outer⟩,h)

def wrap (c : Observer) (h : Memory) (target : ObjectId) : Graph × Memory :=
  let (id,t) := h.allocate {}
  (⟨c,target,id⟩,t)

def setup : Option (Graph × Memory) := do
  let (c,h) := observe IteratorInputs.start
  let (cls,t) ← IteratorLazy.declare h none
  let (target,z) ← IteratorLazy.create t cls none
  return wrap c z target

def Prepared (g : Graph) (h : Memory) :=
  ∃ c t cls u i z, observe IteratorInputs.start = (c,t) ∧ IteratorLazy.Declared t none cls u ∧
    IteratorLazy.Created u cls none i z ∧ wrap c z i = (g,h)

theorem prepared {g h} (ok : setup = some (g,h)) : Prepared g h := by
  unfold setup at ok
  cases first : observe IteratorInputs.start with
  | mk c t =>
    rw [first] at ok
    obtain ⟨⟨cls,u⟩,declared,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨⟨i,z⟩,made,eq⟩ := Assign.bind_some_iff.mp rest
    exact ⟨c,t,cls,u,i,z,first,IteratorLazy.declared declared,IteratorLazy.created made,
      Option.some.inj eq⟩

def link (c : Observer) (_ : Memory) (id : ObjectId) : Proxies.Link :=
  if id = c.outer then .live c.dummy c.handler else .ordinary

def route (g : Graph) (h : Memory) (id : ObjectId) : Proxies.Link :=
  if id = g.proxy then .live g.target g.relay.outer else link g.relay h id

theorem target_fresh {c h i g t} (ok : wrap c h i = (g,t)) :
    h.node g.proxy = none ∧ t.node g.proxy = some {} ∧
    (∀ j o, h.node j = some o → t.node j = some o) ∧
    route g t g.proxy = .live i c.outer := by
  cases ok
  exact ⟨h.allocate_fresh {},h.node_allocate _,fun _ _ has => Heap.allocate_preserves has _,
    ite_eq_left rfl⟩

def label : Proxies.Method → String
  | .read => "get"
  | .write => "set"
  | .own => "getOwnPropertyDescriptor"
  | .define => "defineProperty"
  | .keys => "ownKeys"
  | .setPrototype => "setPrototypeOf"
  | .preventExtensions => "preventExtensions"
  | .isExtensible => "isExtensible"

end JsProof.Test262.IteratorTrap
