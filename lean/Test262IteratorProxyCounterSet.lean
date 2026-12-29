import Test262IteratorTrap
import ObjectProxySet

/-! OrdinarySetWithOwnDescriptor on a writable class field with
a forwarding proxy receiver. Reflect.set performs two further
internal methods on the receiver. Each lookup and each trap has
its own input and output heap. Only existing, fully mutable data
properties are supported on this path. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.IteratorProxyCounter
open Objects
open GeneratorMeta (V guarded)
open IteratorTrace (Memory Cell root stuck)
open IteratorTrap (Graph emit Emitted emitted actual label)
open Reflection.Trap (arguments descriptor)

def field (h : Memory) (target : ObjectId) (k : Key) : Option V := do
  let o ← h.node target
  let some (.data v true true true) := o.own k | none
  return v

theorem mutable_field {h i k v} (ok : field h i k = some v) :
    ∃ o, h.node i = some o ∧ o.own k = some (.fresh v) := by
  obtain ⟨o,has,found⟩ := Assign.bind_some_iff.mp ok
  refine ⟨o,has,?_⟩
  split at found
  next hit => cases found; exact hit
  · cases found

def report (g : Graph) (h : Memory) (fn handler target : ObjectId) (k : Key) :
    Option (Outcome Cell Proxies.Report) := do
  guard (decide (actual g h fn handler target (.object g.proxy)))
  let (args,t) := arguments root target h (.own k)
  let u ← emit t g.relay.log (label .own) args
  let v ← field u target k
  let fields := Properties.Fields.full (.fresh v)
  -- The descriptor object created by Reflect has only own data
  -- fields. No property of the descriptor is exposed to user code.
  let (_,z) := u.allocate (descriptor root fields)
  return (.normal (.full fields.complete),z)

theorem reported {g h fn handler target k out}
    (ok : report g h fn handler target k = some out) :
    actual g h fn handler target (.object g.proxy) ∧
    ∃ t o v, Emitted h g.relay.log "getOwnPropertyDescriptor"
      (arguments root target h (.own k)).1 t ∧ t.node target = some o ∧
      o.own k = some (.fresh v) ∧ out.1 = .normal (.full (.fresh v)) := by
  obtain ⟨_,checked,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨t,logged,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨v,found,eq⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨o,has,entry⟩ := mutable_field found
  cases eq
  exact ⟨of_decide_eq_true (guarded checked),t,o,v,emitted logged,has,entry,rfl⟩

def inspecting (g : Graph) : Proxies.Hooks Cell :=
  { IteratorTrap.proxy g with own := fun h fn handler target k =>
      (report g h fn handler target k).getD (.typeError,(stuck h).2) }

def update (k : Key) (v : V) : Reflection.Action := .define k {value := some v}

def define (g : Graph) (k : Key) (v : V) : Proxies.Trapped Cell Bool :=
    fun h fn handler target => do
  guard (decide (actual g h fn handler target (.object g.proxy)))
  let (args,t) := arguments root target h (update k v)
  let u ← emit t g.relay.log (label .define) args
  let (.normal true,z) ← Proxies.ordinaryDefine .valueOnly k v u target | none
  -- The successful trap must still leave a compatible descriptor.
  let w ← field z target k
  guard (decide (w = v))
  return (.normal true,z)

theorem defined {g h fn handler target k v out}
    (ok : define g k v h fn handler target = some out) :
    actual g h fn handler target (.object g.proxy) ∧
    ∃ t z o, Emitted (arguments root target h (update k v)).2 g.relay.log
      "defineProperty" (arguments root target h (update k v)).1 t ∧
      Proxies.ordinaryDefine .valueOnly k v t target = some (.normal true,z) ∧
      z.node target = some o ∧ o.own k = some (.fresh v) ∧ out = (.normal true,z) := by
  obtain ⟨_,checked,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨t,logged,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨result,applied,rest⟩ := Assign.bind_some_iff.mp rest
  split at rest
  next eq =>
    obtain ⟨w,found,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨_,same,done⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨o,has,entry⟩ := mutable_field found
    cases eq
    cases of_decide_eq_true (guarded same)
    cases done
    exact ⟨of_decide_eq_true (guarded checked),t,_,o,emitted logged,applied,has,entry,rfl⟩
  · cases rest

def viaReceiver (g : Graph) (h : Memory) (k : Key) (v : V) := do
  let (.normal (some (.data _ true true true)),t) ←
    Proxies.own (inspecting g) h g.proxy k | none
  Proxies.dispatch (inspecting g) .define (Proxies.ordinaryDefine .valueOnly k v)
    (define g k v) t g.proxy

def write (g : Graph) (h : Memory) (fn handler target : ObjectId)
    (k : Key) (v receiver : V) : Option (Outcome Cell Bool) := do
  guard (decide (actual g h fn handler target receiver))
  let (args,t) := arguments root target h (.write k v receiver)
  let u ← emit t g.relay.log (label .write) args
  let _ ← field u target k
  viaReceiver g u k v

theorem receiver_order {g h fn handler target k v receiver out}
    (ok : write g h fn handler target k v receiver = some out) :
    actual g h fn handler target receiver ∧
    ∃ t o old w z, Emitted h g.relay.log "set" (arguments root target h (.write k v receiver)).1 t ∧
      t.node target = some o ∧ o.own k = some (.fresh old) ∧
      Proxies.own (inspecting g) t g.proxy k = some (.normal (some (.fresh w)),z) ∧
      Proxies.dispatch (inspecting g) .define (Proxies.ordinaryDefine .valueOnly k v)
        (define g k v) z g.proxy = some out := by
  obtain ⟨_,checked,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨t,logged,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨v,found,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨o,has,entry⟩ := mutable_field found
  obtain ⟨result,seen,rest⟩ := Assign.bind_some_iff.mp rest
  split at rest
  next eq =>
    cases eq
    exact ⟨of_decide_eq_true (guarded checked),t,o,v,_,_,emitted logged,has,entry,seen,rest⟩
  · cases rest

def proxy (g : Graph) : Proxies.Hooks Cell :=
  { inspecting g with write := fun h fn handler target k v receiver =>
      (write g h fn handler target k v receiver).getD (.typeError,(stuck h).2) }

end JsProof.Test262.IteratorProxyCounter
