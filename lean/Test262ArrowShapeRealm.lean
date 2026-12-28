import Test262ArrowBindingsClosure
import Test262ClassForbiddenMethod
import Test262Assert

/-!
ECMA-262 (2025), §§10.2.4, 15.3, 17.1 and 20.2.3. The observed
functions are arrows, even in sloppy code. The ordinary-object projection
retains Function.prototype and Object.prototype. It observes no extension
to either prototype. An arrow returned as a Script completion has not run.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ArrowShape
open GeneratorMeta (V num key ascii str unpack repack)
open Objects (Heap Key Outcome Object ObjectId Descriptor)
open Values (Datum Text Number)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken numberToken)
open FunctionNew.Read (Reader)
open AnnexProperty (allowed permit)
open Classes.Restricted (RestrictedKey)
open GeneratorMeta (fn flag)

inductive Body where
  | empty
  | nestedArrow
  | nestedFunction
  deriving Repr, Lean.ToExpr

def Body.arity : Body → Nat
  | .empty => 0
  | _ => 1

def Body.node (b : Body) (name : String) : Object := fn 1 name b.arity

theorem Body.linked (b : Body) (name : String) :
    (b.node name).prototype = some 1 ∧ (b.node name).extensible = true ∧
    (b.node name).own (key "name") = some (.data (str name) false false true) ∧
    (b.node name).own (key "length") = some (.data (num b.arity) false false true) ∧
    (b.node name).own (key "prototype") = none :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem empty_agrees (name) :
    Body.empty.node name = ArrowBindings.Definition.node ⟨.empty,.empty⟩ name := rfl

theorem Body.absent (b : Body) (name : String) (k : RestrictedKey) :
    (b.node name).own (key k.text) = none := by cases k <;> rfl

/-- The only uses of the accessors are indirect, via ordinary [[Get]]
and [[Set]]. Their public identities are never inspected by these Scripts.
The ECMA-262 installation uses shared. The second layout exercises the
invariance of the readings to distinct host accessor identities. -/
inductive Layout where
  | shared | separate
  deriving Repr

def Layout.getter (l : Layout) (k : RestrictedKey) : ObjectId :=
  match l,k with
  | .shared,_ | .separate,.caller => 2
  | .separate,.arguments => 4

def Layout.setter (l : Layout) (k : RestrictedKey) : ObjectId :=
  match l,k with
  | .shared,_ => 2
  | .separate,.caller => 3
  | .separate,.arguments => 5

def Layout.poison (l : Layout) (k : RestrictedKey) : Descriptor :=
  .accessor (some (l.getter k)) (some (l.setter k)) false true

def Layout.parent (l : Layout) := fn 0 "" 0
  [(key "caller",l.poison .caller),(key "arguments",l.poison .arguments)]

theorem Layout.installed (l : Layout) (k : RestrictedKey) :
    l.parent.own (key k.text) = some (l.poison k) := by cases k <;> rfl

abbrev Log := List (ObjectId × V × List V)
abbrev Store := Heap Log

def thrower : Object := { prototype := some 1, extensible := false }

def realm (l : Layout) : Store :=
  ⟨[{},l.parent,thrower,thrower,thrower,thrower],[]⟩

structure Anchored (l : Layout) (h : Store) : Prop where
  base : h.node 0 = some {}
  parent : h.node 1 = some l.parent

theorem anchored (l) : Anchored l (realm l) := ⟨rfl,rfl⟩

theorem Anchored.allocate {l h} (s : Anchored l h) (o) : Anchored l (h.allocate o).2 :=
  ⟨Heap.allocate_preserves s.base o,Heap.allocate_preserves s.parent o⟩

structure Live (l : Layout) (h : Store) (i : ObjectId) (name : String) (body : Body) : Prop
    extends Anchored l h where
  target : h.node i = some (body.node name)

def create (h : Store) (name : String) (b : Body) := h.allocate (b.node name)

theorem created {l h} (s : Anchored l h) (name : String) (b : Body) :
    let (i,u) := create h name b
    h.node i = none ∧ Live l u i name b ∧ u.extra = h.extra :=
  ⟨h.allocate_fresh (b.node name),⟨s.allocate _,h.node_allocate _⟩,rfl⟩

variable {l : Layout} {h : Store} {i : ObjectId} {name : String} {b : Body}

theorem Live.allocate (s : Live l h i name b) (o : Object) :
    Live l (h.allocate o).2 i name b :=
  ⟨s.toAnchored.allocate o,Heap.allocate_preserves s.target _⟩

theorem Live.prototype (s : Live l h i name b) :
    Objects.Search h i (key "prototype") 3 none :=
  .parent s.target (b.linked name).2.2.2.2 rfl
    (.parent s.parent rfl rfl (.missing s.base rfl rfl))

theorem Live.inherited (s : Live l h i name b) (k : RestrictedKey) :
    Objects.Search h i (key k.text) 3 (some ⟨1,l.poison k⟩) :=
  .parent s.target (b.absent name k) rfl (.own s.parent (l.installed k))

def record (h : Store) (callee : ObjectId) (base : V) (args : List V) : Store :=
  {h with extra := h.extra ++ [(callee,base,args)]}

def invoke : Objects.Calls Log := fun callee base args h =>
  (.typeError,record h callee base args)

theorem Live.recorded (s : Live l h i name b) (callee base args) :
    Live l (record h callee base args) i name b :=
  ⟨⟨s.base,s.parent⟩,s.target⟩

theorem Live.getter (s : Live l h i name b) (k : RestrictedKey) :
    Objects.Get invoke h i (key k.text) (.object i) 3
      (.typeError,record h (l.getter k) (.object i) []) :=
  ⟨_,s.inherited k,.getter⟩

theorem Live.setter (s : Live l h i name b) (k : RestrictedKey) (v : V) :
    Objects.Set invoke h i (key k.text) v (.object i) 3
      (.typeError,record h (l.setter k) (.object i) [v]) :=
  ⟨_,s.inherited k,.setter⟩

end JsProof.Test262.ArrowShape
