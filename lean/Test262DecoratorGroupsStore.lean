import Test262DecoratorGroupsSyntax
import ObjectClassDefine
import Test262ClassPrivate

/-!
Bindings and concrete ordinary object creation. Intrinsics and the
anonymous class name inferred for var C and block-local var D agree
with the restricted named evaluations. The empty functions never read
their parameters or this. This fragment omits unobserved lexical frames
and does not accept an arbitrary function body.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DecoratorGroups
open JsProof.Objects
open JsProof.Values (Datum Text)
open Classes (Store)

/-- The three metadata keys here contain only ASCII characters. -/
def key (s : String) := Key.string ((bytes s).map Char.toNat)

def num (n : Nat) := Objects.Value.primitive (.number (.ofNat n))

def hidden (s : String) (v : Objects.Value) (w := false) : Key × Descriptor :=
  (key s,.data v w false true)

def link (id : ObjectId) (w : Bool) : Key × Descriptor :=
  (key "prototype",.data (.object id) w false false)

/-- A name may contain non-ASCII letters or format controls. Use the
    decoded UTF-16 name for both function metadata and property keys. -/
def functionObject (name : Text) (arity : Nat) (extra : List (Key × Descriptor) := []) : Object :=
  { prototype := some 1, properties := hidden "length" (num arity) ::
    (key "name", .data (.primitive (.text name)) false false true) :: extra }

def ordinaryPrototype (id : ObjectId) : Object :=
  {prototype := some 0, properties := [hidden "constructor" (.object id) true]}

/-- IDs 0 and 1 stand for the ordinary Object and Function prototypes.
    No inherited materialized property is needed by the accepted reads. -/
def initial : Store := ⟨[{}, {prototype := some 0}],{}⟩

inductive Code where
  | factory | empty | arrow
  deriving DecidableEq, Repr

structure World where
  heap : Store := initial
  locals : List (Label × ObjectId) := []
  member : Option ObjectId := none
  owner : Option ObjectId := none
  bodies : List (ObjectId × Code) := []

def World.code (w : World) (id : ObjectId) : Option Code := Classes.lookup id w.bodies

def World.bound (w : World) (n : Label) : Option ObjectId := Classes.lookup n w.locals

abbrev empty : World := {}

def World.allocate (w : World) (o : Object) : ObjectId × World :=
  let (id,h) := w.heap.allocate o
  (id,{w with heap := h})

def World.create (w : World) (obj : Object) (code : Code) : ObjectId × World :=
  let (id,t) := w.allocate obj
  (id,{t with bodies := (id,code)::t.bodies})

theorem lookup_created (w : World) (o : Object) (c : Code) :
    (w.create o c).2.code (w.create o c).1 = some c := by
  change Classes.lookup w.heap.nodes.length ((w.heap.nodes.length,c)::w.bodies) = _
  rw [Classes.lookup, ite_eq_left rfl]

theorem fresh_created (w : World) (o : Object) (c : Code) :
    (w.create o c).1 = w.heap.nodes.length ∧
    (w.create o c).2.heap.nodes.length = w.heap.nodes.length + 1 := by
  refine ⟨rfl,?_⟩
  change (w.heap.nodes ++ [o]).length = _
  rw [List.length_append]
  rfl

def World.install (w : World) (id : ObjectId) (k : Key) (d : Descriptor) : Option World := do
  let (.normal (.object out),h) ← ClassDefinition.install w.heap id k d | none
  guard (out == id)
  some {w with heap := h}

theorem installed {w t : World} {id : ObjectId} {k d}
    (ok : w.install id k d = some t) : ClassDefinition.Defined w.heap id k d t.heap := by
  unfold World.install at ok
  cases h : ClassDefinition.install w.heap id k d with
  | none => rw [h] at ok; cases ok
  | some pair =>
    obtain ⟨out,u⟩ := pair
    rw [h] at ok
    cases out with
    | normal v =>
      cases v with
      | object o =>
        change (do guard (o == id); some {w with heap := u}) = some t at ok
        cases e : o == id with
        | false => rw [e] at ok; cases ok
        | true =>
          rw [e] at ok
          cases ok
          have eq := Nat.eq_of_beq_eq_true e
          subst o
          exact ClassDefinition.install_iff.mp h
      | _ => cases ok
    | _ => cases ok

def makeFunction (w : World) (name : Text) (code : Code) : ObjectId × World :=
  let (p,t) := w.allocate (ordinaryPrototype (w.heap.nodes.length+1))
  t.create (functionObject name 0 [link p true]) code

def World.bindName (w : World) (n : Label) (id : ObjectId) : World :=
  {w with locals := (n,id)::w.locals}

def declare : World → List Label → World
  | w,[] => w
  | w,n::ns =>
    let (id,t) := makeFunction w n.units .empty
    declare (t.bindName n id) ns

def aliasAll (id : ObjectId) : World → List Label → World
  | w,[] => w
  | w,n::ns => aliasAll id (w.bindName n id) ns

def putMethods (owner : ObjectId) : World → List Label → Option World
  | w,[] => some w
  | w,n::ns => do
    let (id,t) := w.create (functionObject n.units 0) .empty
    let u ← t.install owner (.string n.units) (.fresh (.object id))
    putMethods owner u ns

def beginScript (p : Prelude) : Option World :=
  match p.kind with
  | .functions => some (declare empty p.names)
  | .aliases =>
    let (id,w) := makeFunction empty ((bytes "decorator").map Char.toNat) .factory
    some (aliasAll id w p.names)
  | .methods =>
    let (id,w) := empty.allocate {prototype := some 0}
    putMethods id {w with member := some id} p.names

structure Class where
  ctor : ObjectId
  proto : ObjectId
  inner : Bool
  deriving Repr, DecidableEq

def newClass (w : World) (inner : Bool) : Class × World :=
  let (p,t) := w.allocate (ordinaryPrototype (w.heap.nodes.length+1))
  let (id,u) := t.allocate (functionObject [if inner then 68 else 67] 0 [link p false])
  (⟨id,p,inner⟩,u)

theorem class_ids (w : World) (inner : Bool) :
    (newClass w inner).1.ctor = w.heap.nodes.length+1 ∧
    (newClass w inner).1.proto = w.heap.nodes.length := by
  change (w.heap.nodes ++ [ordinaryPrototype (w.heap.nodes.length+1)]).length =
    w.heap.nodes.length+1 ∧ w.heap.nodes.length = _
  rw [List.length_append]
  exact ⟨rfl,rfl⟩

end JsProof.Test262.DecoratorGroups
