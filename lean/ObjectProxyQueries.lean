import ObjectProxyForwardRun
import ObjectProxyHas

/-!
ECMA-262 §§10.1.7–8 and 10.5.7–8. Compose ordinary search with
arbitrary method-free proxy layers. Active traps require an ordinary
target. A trapping Get receives the incoming receiver. A HasProperty
trap receives no receiver and can report true without validation.
Non-normal completions bypass all descriptor checks.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Proxies.Forward
open Values

variable {S : Type}

structure Queries (S : Type) where
  links : Links S
  readMethod : Lookup S
  hasMethod : Lookup S
  accessors : Calls S
  trap : Heap S → ObjectId → Value → List Value → Option (Outcome S Value)

def Queries.hasOps (q : Queries S) : Presence.Hooks S :=
  ⟨q.links,q.hasMethod,q.trap⟩

def hasTrap (q : Queries S) (k : Key) : Trapped S Bool := fun h f owner target =>
  if q.links h target = .ordinary then
    Presence.route q.hasOps target owner k (some f) h
  else none

def has (q : Queries S) (k : Key) (fuel : Nat) : Direct S Bool :=
  through q.links q.hasMethod (fun h i => Presence.direct h i k) (hasTrap q k) fuel

def getPlain (q : Queries S) (k : Key) (self : Value) : Direct S Value := fun h i =>
  Objects.get q.accessors h i k self h.nodes.length

def getTrap (q : Queries S) (k : Key) (self : Value) : Trapped S Value :=
  fun h f owner target => do
    guard (q.links h target = .ordinary)
    let out ← q.trap h f (.object owner) [.object target,Presence.keyValue k,self]
    validate target out (fun obj v => honorsRead v (obj.own k))

def read (q : Queries S) (k : Key) (self : Value) (fuel : Nat) : Direct S Value :=
  through q.links q.readMethod (getPlain q k self) (getTrap q k self) fuel

variable {q : Queries S} {h t u : Heap S} {i owner target f n : Nat} {k : Key} {self : Value}

theorem get_forwards (live : q.links h i = .live target owner)
    (absent : q.readMethod h owner = some (.normal none,t)) :
    read q k self (n+1) h i = read q k self n t target :=
  only_target live absent

theorem has_forwards (live : q.links h i = .live target owner)
    (absent : q.hasMethod h owner = some (.normal none,t)) :
    has q k (n+1) h i = has q k n t target := only_target live absent

theorem selected_get {v obj} (live : q.links h i = .live target owner)
    (selected : q.readMethod h owner = some (.normal (some f),t))
    (ordinary : q.links t target = .ordinary)
    (ran : q.trap t f (.object owner) [.object target,Presence.keyValue k,self] =
      some (.normal v,u)) (stored : u.node target = some obj) :
    read q k self (n+1) h i = checked (honorsRead v (obj.own k)) u v := by
  rw [read,only_trap live selected,getTrap]
  simp only [guard,ordinary,↓reduceIte]
  rw [ran]
  exact validate_normal stored v (fun o value => honorsRead value (o.own k))

theorem selected_has {out} (live : q.links h i = .live target owner)
    (selected : q.hasMethod h owner = some (.normal (some f),t))
    (ordinary : q.links t target = .ordinary) :
    has q k (n+1) h i = some out ↔ Presence.Routed q.hasOps target owner k (some f) t out := by
  rw [has,only_trap live selected,hasTrap,ite_eq_left ordinary]
  exact Presence.route_iff

theorem has_base {out} (ordinary : q.links h i = .ordinary) :
    has q k (n+1) h i = some out ↔ Presence.Found h i k out := by
  rw [has,only_ordinary ordinary]
  exact Presence.direct_iff

theorem read_base {out} (ordinary : q.links h i = .ordinary) :
    read q k self (n+1) h i = some out ↔
      Get q.accessors h i k self h.nodes.length out := by
  rw [read,only_ordinary ordinary]
  exact get_iff.symm

def child (h : Heap S) (proto : ObjectId) := h.allocate {prototype := some proto}

theorem descends (h : Heap S) (proto : ObjectId) (k : Key) :
    let (id,t) := child h proto
    h.node id = none ∧ ∃ obj, t.node id = some obj ∧ obj.prototype = some proto ∧
      obj.own k = none ∧ (∀ i o, h.node i = some o → t.node i = some o) :=
  ⟨h.allocate_fresh {prototype := some proto},_,h.node_allocate {prototype := some proto},
    rfl,rfl,fun _ _ site => Heap.allocate_preserves site {prototype := some proto}⟩

end JsProof.Objects.Proxies.Forward
