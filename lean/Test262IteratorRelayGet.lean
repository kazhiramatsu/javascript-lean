import Test262IteratorRelayRealm

/-! The item returned by Reflect.get is bound to the receiver
of the handler lookup. In the nested variant an arrow function
calls the fetched method with that same receiver and creates a
proxy around the result. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.IteratorRelay
open Objects
open GeneratorMeta (V key guarded)
open IteratorTrace (Memory Cell Response stuck root)
open IteratorTrap (Observer Graph capture emit captured emitted Emitted Captured)
open IteratorInputs (hooks)
open Keyed.Constructor (nextKey)
open Assignment.Closing (returnKey)

def methodId (s : State) (k : Key) (id : ObjectId) :=
  if k = IteratorStream.iteratorKey then decide (s.identity = some id)
  else if k = nextKey then decide (s.next = id)
  else if k = returnKey then decide (s.leave = some id)
  else false

def bindResult (s : State) (k : Key) : Response → Option Response
  | (.normal (.object fn),t) => do
    guard (methodId s k fn)
    let (id,u) := closeOver t fn s.graph.relay.outer
    return (.normal (.object id),u)
  | (.normal (.primitive .undef),t) => some (.normal .undef,t)
  | _ => none

theorem bound_function {s k fn h id u}
    (ok : bindResult s k (.normal (.object fn),h) = some (.normal (.object id),u)) :
    methodId s k fn = true ∧ h.node id = none ∧
    binding u id = some ⟨fn,.object s.graph.relay.outer,[]⟩ := by
  obtain ⟨_,test,eq⟩ := Assign.bind_some_iff.mp ok
  cases eq
  exact ⟨guarded test,captures ..⟩

def trap (s : State) (h : Memory) (fn handler target : ObjectId) (k : Key) (self : V) :=
  ((IteratorTrap.reflect s.graph h fn handler target k self).bind (bindResult s k)).getD (stuck h)

def outer (s : State) (h : Memory) (k : Key) :=
  Proxies.get { IteratorTrap.proxy s.graph with read := trap s }
    hooks.call h s.graph.proxy k (.object s.graph.proxy)

-- In the inner read the explicit receiver is the new proxy. That
-- differs from a lookup of the get trap on the handler proxy itself.
def readTarget (c : Observer) (h : Memory) (id : ObjectId) (k : Key) :=
  Proxies.get {IteratorTrap.inner c with read := IteratorTrap.factory {c with outer := id}}
    hooks.call h c.outer k (.object id)

def absent (h : Memory) (c : Observer) (name : String) : Bool :=
  decide (search h c.handler (key name) h.nodes.length = some none)

theorem no_trap {h c name} (ok : absent h c name = true) :
    Get hooks.call h c.handler (key name) (.object c.handler) h.nodes.length (.normal .undef,h) :=
  get_iff.mpr (by unfold absent at ok; rw [Objects.get,of_decide_eq_true ok]; rfl)

def invariant (c : Observer) (h : Memory) (k : Key) (v : V) : Option Response := do
  guard (absent h c "getOwnPropertyDescriptor")
  let fallback := {Proxies.inert with link := IteratorTrap.link c}
  let (.normal desc,t) ← Proxies.own fallback h c.outer k | none
  Proxies.checked (Proxies.honorsRead v desc) t v

def args (c : Observer) (h : Memory) (i : ObjectId) (k : Key) :=
  (Reflection.Trap.arguments root c.outer h (.read k (.object i))).1

def nested (c : Observer) (h : Memory) (i : ObjectId) (k : Key) : Option Response := do
  guard (decide (innerTarget h i = some c.outer))
  let (_,t) ← capture c h c.outer (key "get")
  let u ← emit t c.log "get" (args c t i k)
  let (.normal (.object item),v) ← readTarget c u i k | none
  let (fn,z) := closeOver v item c.outer
  invariant c z k (.object fn)

def Nested (c : Observer) (h : Memory) (i : ObjectId) (k : Key) (out : Response) :=
  innerTarget h i = some c.outer ∧
    ∃ trapId t u item v, Captured c h c.outer (key "get") trapId t ∧
      Emitted t c.log "get" (args c t i k) u ∧
      readTarget c u i k = some (.normal (.object item),v) ∧
      let (fn,z) := closeOver v item c.outer
      invariant c z k (.object fn) = some out

theorem nested_get {c h i k out} (ok : nested c h i k = some out) : Nested c h i k out := by
  obtain ⟨_,checked,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨fn,t⟩,got,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨u,logged,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨result,read,rest⟩ := Assign.bind_some_iff.mp rest
  split at rest
  next eq =>
    cases eq
    exact ⟨of_decide_eq_true (guarded checked),fn,t,u,_,_,captured got,emitted logged,read,rest⟩
  · cases rest

def read (s : State) (h : Memory) (id : ObjectId) (k : Key) : Option Response :=
  if id = s.graph.proxy then outer s h k else nested s.graph.relay h id k

end JsProof.Test262.IteratorRelay
