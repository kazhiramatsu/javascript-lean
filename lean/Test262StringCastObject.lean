import Test262StringCastHistory

/-! Allocate the object before evaluating its unique data properties.
Each method closes over its existing counter binding. Reassigning the
object variable leaves the previous identity and all closures intact. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.StringCast
open Objects
open Values (Datum)
open StringScripts (World proto)

structure Frame where
  heap : World := StringScripts.initial
  methods : Registry := []

inductive Entry where
  | datum (d : Datum)
  | method (m : Method)
  deriving Repr, Lean.ToExpr

abbrev Fields := List (Key × Entry)

inductive Initializer where
  | datum (d : Datum)
  | object (fields : Fields)
  deriving Repr, Lean.ToExpr

def field (x : Frame) : Entry → Descriptor × Frame
  | .datum d => (.fresh (.primitive d),x)
  | .method m =>
    let (id,h) := x.heap.allocate {}
    (.fresh (.object id),⟨h,(id,m) :: x.methods⟩)

theorem captured (x : Frame) (m : Method) :
    let i := x.heap.nodes.length
    let out := field x (.method m)
    x.heap.node i = none ∧ out.2.heap.node i = some {} ∧
    out.1 = .fresh (.object i) ∧ method out.2.methods i = some m := by
  refine ⟨x.heap.allocate_fresh {},x.heap.node_allocate {},rfl,?_⟩
  let i := x.heap.nodes.length
  change method ((i,m) :: x.methods) i = _
  rw [method,List.find?_cons]
  dsimp only
  rw [show (i == i) = true from Nat.beq_refl _]
  rfl

def fill (i : ObjectId) : Fields → Frame → Option Frame
  | [],x => some x
  | (k,e) :: rest,x => do
    let o ← x.heap.node i
    if o.own k = none then
      let (d,t) := field x e
      fill i rest {t with heap := t.heap.setNode i (o.put k d)}
    else none

inductive Filled (i : ObjectId) : Fields → Frame → Frame → Prop
  | done : Filled i [] x x
  | next : x.heap.node i = some o → o.own k = none → field x e = (d,t) →
      Filled i rest {t with heap := t.heap.setNode i (o.put k d)} u →
      Filled i ((k,e) :: rest) x u

theorem filled (ok : fill i fields x = some u) : Filled i fields x u := by
  induction fields generalizing x with
  | nil => cases ok;exact .done
  | cons kv _ ih =>
    obtain ⟨key,e⟩ := kv
    obtain ⟨o,node,tail⟩ := Assign.bind_some_iff.mp ok
    split at tail
    next empty => exact .next node empty rfl (ih tail)
    next => cases tail

def load (x : Frame) : Initializer → Option (Objects.Value × Frame)
  | .datum d => some (.primitive d,x)
  | .object fields => do
    let (i,h) := x.heap.allocate (proto 0)
    return (.object i,← fill i fields {x with heap := h})

inductive Initialized (x : Frame) : Initializer → Objects.Value → Frame → Prop
  | datum : Initialized x (.datum d) (.primitive d) x
  | object : x.heap.allocate (proto 0) = (i,h) → x.heap.node i = none →
      h.node i = some (proto 0) → Filled i fields {x with heap := h} t →
      Initialized x (.object fields) (.object i) t

theorem initialized (ok : load x init = some (v,t)) : Initialized x init v t := by
  cases init with
  | datum => cases ok; exact .datum
  | object fields =>
    obtain ⟨_,built,rest⟩ := Assign.bind_some_iff.mp ok
    cases rest
    exact .object rfl (x.heap.allocate_fresh (proto 0)) (x.heap.node_allocate _) (filled built)

end JsProof.Test262.StringCast
