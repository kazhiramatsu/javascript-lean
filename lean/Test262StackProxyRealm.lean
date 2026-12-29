import Test262StackProxyReport

/-!
Install a distinct live proxy, its handler and method slots. Trap selection does ordinary lookup. A handler with allowProxyTraps restricts the accepted calls to the two overrides. An unexpected trap cannot satisfy any accepted trace. The custom Sentinel constructor allocates a fresh error payload for each throw.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StackProxy
open JsProof.Values JsProof.Objects
open GlobalVisibility (ascii varKey)
open ErrorRender (text)
open StackAccess (V key home start)
open JsProof.Objects.Proxies (Method Link)
open JsProof.Objects.Properties (Fields Field)

open JsProof.Objects.Proxies.Forward (ordinaryLookup)
open JsProof.Objects.Proxies.Forward.Mutations (API)

def base : World := ⟨start.nodes,[]⟩
def push (h : World) (o : Object) := (h.allocate o).2
def plain : Object := {prototype := some 0}
def old (s : Text) : Object := plain.put key (.fresh (text s))

def sentinel := base.nodes.length
def sentinelProto := sentinel+1
def main := GeneratorMeta.fn 1 "Sentinel" 0
  [(ErrorIdentity.prototypeKey,.data (.object sentinelProto) true false false)]
def proto := plain.put ErrorIdentity.constructorKey (.data (.object sentinel) true false true)
def withSentinel := push (push base main) proto
def instanceNode : Object := {prototype := some sentinelProto}

def raise (h : World) : Outcome History A :=
  (.throwValue (.object h.nodes.length),push h instanceNode)

structure Caught (h : World) (i : ObjectId) : Prop where
  proto : h.node i = some instanceNode
  identity : Get inert h i ErrorIdentity.constructorKey (.object i) 2 (.normal (.object sentinel),h)

theorem created {h : World} (root : h.node sentinelProto = some proto) :
    Caught (push h instanceNode) h.nodes.length :=
  ⟨h.node_allocate _,⟨_,.parent (h.node_allocate instanceNode) rfl rfl
      (.own (Heap.allocate_preserves root _) (Object.own_put _ _ _)),.data⟩⟩

inductive Action where
  | reject | sudden | logDefine | logWrite | acknowledge
  deriving Repr, Lean.ToExpr

structure Setup where
  target : ObjectId
  first : ObjectId
  action : Action
  method : Method

def Setup.owner (p : Setup) := p.first + 3
def Setup.proxy (p : Setup) := p.first + 4

def label : Method → String
  | .own => "getOwnPropertyDescriptor"
  | .write => "set"
  | .define => "defineProperty"
  | _ => "unexpected"

def Setup.fn (p : Setup) : Method → ObjectId
  | .own => p.first
  | .write => p.first + 1
  | .define => p.first + 2
  | _ => p.first + 5

def Setup.handlers (p : Setup) : Object :=
  let selected := plain.put (varKey (label p.method)) (.fresh (.object (p.fn p.method)))
  match p.action with
  | .reject | .sudden => selected
  | _ => selected.put (varKey (label .own)) (.fresh (.object (p.fn .own)))

def begin (h : World) (target : ObjectId) (action : Action) (method : Method) : Setup :=
  ⟨target,h.nodes.length,action,method⟩

def Setup.arity (p : Setup) (m : Method) : Nat :=
  match p.action with
  | .reject | .sudden => 0
  | _ => if m = .own then 2 else 3

def enter (h : World) (p : Setup) : World :=
  push (push (push (push (push h (GeneratorMeta.fn 1 (label .own) (p.arity .own)))
    (GeneratorMeta.fn 1 (label .write) (p.arity .write))) (GeneratorMeta.fn 1 (label .define) (p.arity .define))) p.handlers) {}

def Setup.active (p : Setup) (m : Method) : Bool :=
  match p.action with
  | .reject | .sudden => true
  | _ => decide (m = .own ∨ m = p.method)

def select (p : Setup) (m : Method) : Proxies.Forward.Lookup History := fun h owner => do
  guard (p.active m = true)
  ordinaryLookup inert (fun _ i => decide (i = p.fn m)) (varKey (label m)) h owner

def links (p : Setup) : Proxies.Forward.Links History := fun _ i =>
  if i = p.proxy then .live p.target p.owner else .ordinary

theorem fresh {h : World} (node : h.node target = some o) (a : Action) (m : Method) :
    let p := begin h target a m
    let t := enter h p
    p.proxy ≠ target ∧ t.node p.proxy = some {} ∧ t.node p.owner = some p.handlers ∧
    t.node target = some o := by
  let p := begin h target a m
  have first := Heap.node_lt node
  have n : p.proxy ≠ target := (Nat.ne_of_lt (Nat.lt_of_lt_of_le first (Nat.le_add_right _ 4))).symm
  refine ⟨n,?_,?_,?_⟩
  · unfold enter
    have eq : ∀ z : World, ∀ b, (push z b).nodes.length = z.nodes.length+1 :=
      fun _ _ => List.length_append
    let t := push (push (push (push h (GeneratorMeta.fn 1 (label .own) (p.arity .own)))
      (GeneratorMeta.fn 1 (label .write) (p.arity .write))) (GeneratorMeta.fn 1 (label .define) (p.arity .define))) p.handlers
    have id : t.nodes.length = p.proxy := by unfold t;rw [eq,eq,eq,eq];rfl
    change (push t {}).node p.proxy = _
    rw [← id]
    exact t.node_allocate {}
  · let t := push (push (push h (GeneratorMeta.fn 1 (label .own) (p.arity .own)))
      (GeneratorMeta.fn 1 (label .write) (p.arity .write))) (GeneratorMeta.fn 1 (label .define) (p.arity .define))
    have eq : ∀ z : World, ∀ b, (push z b).nodes.length = z.nodes.length+1 :=
      fun _ _ => List.length_append
    have id : t.nodes.length = p.owner := by unfold t;rw [eq,eq,eq];rfl
    change (push (push t p.handlers) {}).node p.owner = _
    rw [← id]
    exact Heap.allocate_preserves (t.node_allocate _) {}
  · exact Heap.allocate_preserves (Heap.allocate_preserves (Heap.allocate_preserves
      (Heap.allocate_preserves (Heap.allocate_preserves node _) _) _) _) _

end JsProof.Test262.StackProxy
