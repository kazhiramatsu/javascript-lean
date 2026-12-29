import Test262GeneratorMetaProbe

/-!
ECMA-262 (2025) §§25.1.5.3, 20.1.2.8, 20.2.3.3. Separate descriptor lookup and borrowed calls.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.BufferMeta
open JsProof.Values JsProof.Objects
open GeneratorMeta

def ctor : ObjectId := 2
def getter : ObjectId := 3
def method : ObjectId := 4
def species : Key := .symbol 1

/-- Only own data properties and the access path to Function.prototype.call
are observable. The extra slot contains no user state. -/
def initial (enabled : Bool) : World :=
  { helpers := if enabled then .property else .plain
    slots := [(ctor,.ctor),(getter,.builtIn),(method,.builtIn)]
    heap := ⟨[{}, fn objectProto "" 0 [hidden "call" (.object method) true],
      fn functionProto "ArrayBuffer" 1 [(species,.accessor (some getter) none false true)],
      fn functionProto "get [Symbol.species]" 0,
      fn functionProto "call" 1],()⟩ }

def invoke : Calls Unit
  | 3, receiver, _, h => (.normal receiver,h)
  | _, _, _, h => (.typeError,h)

theorem borrowed (v : V) (args : List V) (h : Store) :
    invoke getter v args h = (.normal v,h) := rfl

theorem ordinary (v : V) (enabled : Bool) :
    Objects.get invoke (initial enabled).heap ctor species v 1 =
      some (.normal v,(initial enabled).heap) := rfl

/-- The projected FromPropertyDescriptor branch for a getter with no setter. -/
def descriptor (h : World) (i : ObjectId) (k : Key) : Option (ObjectId × World) := do
  let obj ← h.heap.node i
  let .accessor (some f) none e c ← obj.own k | none
  return h.fresh .plain { prototype := some objectProto, properties := [(key "get",.fresh (.object f)),(key "set",.fresh .undef),
      (key "enumerable",.fresh (flag e)),(key "configurable",.fresh (flag c))] }

theorem described {h : World} {i k j t} (ok : descriptor h i k = some (j,t)) :
    ∃ o f e c, h.heap.node i = some o ∧ o.own k = some (.accessor (some f) none e c) ∧
      j = h.heap.nodes.length ∧
      (j,t) = h.fresh .plain { prototype := some objectProto, properties := [(key "get",.fresh (.object f)),(key "set",.fresh .undef),
          (key "enumerable",.fresh (flag e)),(key "configurable",.fresh (flag c))] } := by
  rw [descriptor] at ok
  obtain ⟨o,n,ok⟩ := unpack ok
  obtain ⟨d,p,ok⟩ := unpack ok
  cases d with
  | data => cases ok
  | accessor g s e c =>
    cases g with
    | none => cases ok
    | some f =>
      cases s with
      | some _ => cases ok
      | none =>
        cases ok
        exact ⟨o,f,e,c,n,p,rfl,rfl⟩

def accessor (h : World) : Option (ObjectId × World) := do
  let (id,t) ← descriptor h ctor species
  let (.normal (.object f),heap) ← Objects.get invoke t.heap id (key "get") (.object id) 1 | none
  return (f,{t with heap := heap})

/-- Invoke Function.prototype.call on the extracted function. The method
lookup uses the function as receiver. The inner call uses the first argument. -/
def dispatch (h : World) (f : ObjectId) (self : V) : Option (V × World) := do
  let (.normal (.object m),a) ← Objects.get invoke h.heap f (key "call") (.object f) 2 | none
  guard (m == method && (h.role f).callable)
  let (.normal v,b) := invoke f self [] a | none
  return (v,{h with heap := b})

theorem dispatched (enabled : Bool) (v : V) :
    dispatch (initial enabled) getter v = some (v,initial enabled) := rfl

theorem accessor_called (enabled : Bool) (v : V) :
    ∃ t, accessor (initial enabled) = some (getter,t) ∧
      t.heap.nodes.length = (initial enabled).heap.nodes.length + 1 ∧
      dispatch t getter v = some (v,t) := by
  exact ⟨((initial enabled).fresh .plain
    { prototype := some objectProto,
      properties := [(key "get",.fresh (.object getter)),(key "set",.fresh .undef),
        (key "enumerable",.fresh (flag false)),(key "configurable",.fresh (flag true))] }).2,
    rfl,rfl,rfl⟩

end JsProof.Test262.BufferMeta
