import Test262RegExpClosureBody

/-! Create one identity for every parsed object and function. Adjacent
getters and setters can contribute the two halves of one accessor.
Prototype methods copied onto an existing value use ordinary [[Set]]. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpClosures
open Objects
open Values (Datum)
open StringScripts (World proto)
open RegExpIterator (functionPrototype)

structure Frame where
  heap : World := RegExpProtocol.initial
  methods : List (ObjectId × Body) := []
  literals : List (ObjectId × RegExpSyntax.Literal) := []

def Frame.method (x : Frame) (i : ObjectId) :=
  (x.methods.find? (fun p => p.1 == i)).map Prod.snd

def Frame.pattern (x : Frame) (i : ObjectId) :=
  (x.literals.find? (fun p => p.1 == i)).map Prod.snd

def Frame.allocate (x : Frame) (b : Body) : ObjectId × Frame :=
  let (i,h) := x.heap.allocate (proto functionPrototype)
  (i,{x with heap := h,methods := (i,b) :: x.methods})

theorem allocated (x : Frame) (b : Body) :
    let (i,y) := x.allocate b
    x.heap.node i = none ∧ y.heap.node i = some (proto functionPrototype) ∧
      y.method i = some b := by
  refine ⟨x.heap.allocate_fresh (proto functionPrototype),x.heap.node_allocate (proto functionPrototype),?_⟩
  dsimp only [Frame.method,Frame.allocate,Heap.allocate]
  rw [List.find?_cons]
  dsimp only
  rw [show (x.heap.nodes.length == x.heap.nodes.length) = true from Nat.beq_refl _]
  rfl

inductive Entry where
  | data (d : Datum)
  | method (body : Body)
  | accessor (setter : Bool) (body : Body)
  deriving Lean.ToExpr

abbrev Fields := List (Key × Entry)

def accessor (set : Bool) (id : ObjectId) : Option Descriptor → Option Descriptor
  | none => some (if set then .accessor none (some id) true true
      else .accessor (some id) none true true)
  | some (.accessor g s true true) =>
    if set then
      if s.isNone then some (.accessor g (some id) true true) else none
    else if g.isNone then some (.accessor (some id) s true true) else none
  | _ => none

def descriptor (x : Frame) (old : Option Descriptor) : Entry → Option (Descriptor × Frame)
  | .data d => if old.isNone then some (.fresh (.primitive d),x) else none
  | .method b =>
    let (id,y) := x.allocate b
    if old.isNone then some (.fresh (.object id),y) else none
  | .accessor setterMode b => do
    let (id,y) := x.allocate b
    return (← accessor setterMode id old,y)

theorem pair (g s : ObjectId) :
    accessor true s (accessor false g none) = some (.accessor (some g) (some s) true true) ∧
    accessor false g (accessor true s none) = some (.accessor (some g) (some s) true true) :=
  ⟨rfl,rfl⟩

def fill (i : ObjectId) : Frame → Fields → Option Frame
  | x,[] => some x
  | x,(k,e) :: rest => do
    let o ← x.heap.node i
    let (d,t) ← descriptor x (o.own k) e
    fill i {t with heap := t.heap.setNode i (o.put k d)} rest

inductive Filled (i : ObjectId) : Frame → Fields → Frame → Prop where
  | nil : Filled i x [] x
  | cons : x.heap.node i = some o → descriptor x (o.own k) e = some (d,t) →
      Filled i {t with heap := t.heap.setNode i (o.put k d)} rest y →
      Filled i x ((k,e) :: rest) y

theorem filled (ok : fill i x fields = some y) : Filled i x fields y := by
  induction fields generalizing x with
  | nil => cases ok;exact .nil
  | cons kv rest ih =>
    obtain ⟨k,e⟩ := kv
    rw [fill] at ok
    obtain ⟨o,node,tail⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨⟨d,t⟩,made,done⟩ := Assign.bind_some_iff.mp tail
    exact .cons node made (ih done)

inductive Initializer where
  | value (v : Term)
  | object (fields : Fields)
  | regexp (pat : RegExpSyntax.Literal)
  | function (body : Body)
  deriving Lean.ToExpr

def create (x : Frame) : Initializer → Option (Objects.Value × Frame)
  | .value e => do
    let (v,h) ← term top x.heap e
    return (v,{x with heap := h})
  | .object fields => do
    let (i,h) := x.heap.allocate (proto 0)
    return (.object i,← fill i {x with heap := h} fields)
  | .regexp pat =>
    let (c,h) := RegExpCursor.create pat x.heap
    some (.object c.id,{x with heap := h,literals := (c.id,pat) :: x.literals})
  | .function body =>
    let (i,y) := x.allocate body
    some (.object i,y)

inductive Created (x : Frame) : Initializer → Objects.Value → Frame → Prop where
  | value : term top x.heap e = some (v,h) → Created x (.value e) v {x with heap := h}
  | object : x.heap.allocate (proto 0) = (i,h) → Filled i {x with heap := h} fs y →
      Created x (.object fs) (.object i) y
  | regexp : RegExpCursor.create pat x.heap = (c,h) → Created x (.regexp pat) (.object c.id)
      {x with heap := h,literals := (c.id,pat) :: x.literals}
  | function : x.allocate b = (i,y) → Created x (.function b) (.object i) y

theorem created (ok : create x init = some (v,y)) : Created x init v y := by
  cases init with
  | value e =>
    rw [create] at ok
    obtain ⟨⟨_,_⟩,hit,done⟩ := Assign.bind_some_iff.mp ok
    cases done;exact .value hit
  | object fields =>
    rw [create] at ok
    dsimp only at ok
    obtain ⟨u,made,done⟩ := Assign.bind_some_iff.mp ok
    cases done;exact .object rfl (filled made)
  | regexp => cases ok;exact .regexp rfl
  | function => cases ok;exact .function rfl

end JsProof.Test262.RegExpClosures
