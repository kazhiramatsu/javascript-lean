import Test262SmSuperDeleteReference

/-!
Represent receiver creation with the existing explicit super() operation. Model a key object's conversion by an observable counter write, to contrast against the no-conversion route.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmSuperDelete
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded V key flag num str repack fn hidden link)
open SmIntrinsicError (Checked Ready)
open FunctionNew (Store deny)
open SmSuperSpread (cls)
open SuperMethod (Scope Environment seek FoundMethod)
open Compound.Property (Hooks Expression)

open SmSuperAccess (constant)
open SmSuperDispatch (Invoked Changed)


def parent : ClassDefinition.Parent := ⟨8,some 7⟩
def base (x : String) := TargetSuper.fresh TargetSuper.origin x 0 intrinsic
def pair (x y : String) := TargetSuper.fresh parent y 0 (base x)
def home := TargetSuper.proto (some 7) 10

def install (h : Store) (i : Nat) (o : Object) (name : String) :=
  let t := (h.allocate (fn 1 name 0)).2
  t.setNode i (o.put (key name) (ClassDefinition.method h.nodes.length))

def Installed (h : Store) (i : Nat) (o : Object) (name : String) :=
  h.node i = some o ∧
  ClassDefinition.Defined (h.allocate (fn 1 name 0)).2 i (key name)
    (ClassDefinition.method h.nodes.length) (install h i o name)

theorem installed {h : Store} {i : Nat} {o : Object} {name : String}
    (hit : h.node i = some o) (vacant : o.own (key name) = none)
    (open_ : o.extensible = true) : Installed h i o name :=
  ⟨hit,ClassDefinition.creates (Heap.allocate_preserves hit _) vacant open_⟩

def plan (ctor : Nat) : SmSuperDispatch.Plan :=
  ⟨ctor,fun i => if i = 8 then some true else none,TargetSuper.build TargetSuper.noBody⟩

def receiver (p : Nat) : Object := {prototype:=some p}
def enter (h : Store) (p : Nat) := (h.allocate (receiver p)).2
def Invokes (h : Store) (ctor proto : Nat) :=
  Invoked (plan ctor) .explicit [] ctor ⟨h,none⟩
    (.normal h.nodes.length,⟨enter h proto,some h.nodes.length⟩)

theorem invokes {h : Store} {c p : Nat} {x : String}
    (hit : h.node c = some (TargetSuper.constructor x 0 8 p)) : Invokes h c p := by
  have choice : SmSuperDispatch.Resolves (plan c) ⟨h,none⟩ 8 true := ⟨_,hit,rfl,rfl⟩
  have full : Get deny h c (key "prototype") (.object c) h.nodes.length
      (.normal (.object p),h) :=
    ⟨_,Search.mono (.own (n:=0) hit rfl) (Nat.lt_of_le_of_lt (Nat.zero_le _) (Heap.node_lt hit)),.data⟩
  have build : (plan c).construct h 8 [] c = some (h.nodes.length,enter h p) := by
    change TargetSuper.build TargetSuper.noBody h 8 [] c = _
    unfold TargetSuper.build FunctionNew.Base.construct
    rw [get_iff.mp full]
    rfl
  exact SmSuperDispatch.forwards choice build .explicit

theorem constructor_unaffected {h t : Store} {x : String} {ctor proto : Nat}
    (before : h.node ctor = some (TargetSuper.constructor x 0 8 proto))
    (different : ctor ≠ proto) (erased : Changed h proto none t) : Invokes t ctor proto :=
  invokes ((erased.other different).trans before)

def counter (n : Nat) : Object := {properties:=[(key "sideEffect",.fresh (num n))]}
def Seen (h : Store) (i n : Nat) :=
  Get deny h i (key "sideEffect") (.object i) 1 (.normal (num n),h)

def assign (i n : Nat) : Expression Unit := fun h =>
  some (.normal (num n),h.setNode i (counter n))

def keyObject (f : Nat) : Object :=
  {prototype:=some 0,properties:=[(key "toString",.fresh (.object f))]}

-- Reify the local environment slot separately from the key object.
def stack (h : Store) (xs : List Object) : Store := ⟨h.nodes ++ xs,()⟩
def block (h : Store) := stack h [counter 0,keyObject (h.nodes.length+2),fn 1 "toString" 0]

theorem three (h : Store) :
    block h = (((h.allocate (counter 0)).2.allocate (keyObject (h.nodes.length+2))).2.allocate
      (fn 1 "toString" 0)).2 := by
  unfold block stack Heap.allocate
  simp only [List.append_assoc, List.cons_append,List.nil_append]


def converted (i obj fn : Nat) (h : Store) (input : V) : Option (Outcome Unit Key) := do
  guard (input = .object obj)
  let (.normal (.object f),_) ← Objects.get deny h obj (key "toString") (.object obj) 1 | none
  guard (f = fn)
  let (.normal value,_) ← Objects.get deny h i (key "sideEffect") (.object i) 1 | none
  guard (value = num 0)
  pure (.normal (.string []),h.setNode i (counter 1))

structure Probe (h : Store) (i obj fn : Nat) : Prop where
  seen : Seen h i 0
  wouldRun : converted i obj fn h (.object obj) = some (.normal (.string []),h.setNode i (counter 1))
  notTrivial : Seen (h.setNode i (counter 1)) i 1

theorem held {P : Prop} [Decidable P] (p : P) : (guard P : Option Unit) = some () := by
  unfold guard
  rw [ite_eq_left p]
  rfl

theorem probe {h : Store} {i obj f : Nat} (slot : h.node i = some (counter 0))
    (object : h.node obj = some (keyObject f)) : Probe h i obj f := by
  have value : Seen h i 0 := ⟨_,.own slot rfl,.data⟩
  have method : Get deny h obj (key "toString") (.object obj) 1 (.normal (.object f),h) :=
    ⟨_,.own object rfl,.data⟩
  refine ⟨value,?_,⟨_,.own (Heap.node_setNode slot _) rfl,.data⟩⟩
  unfold converted
  refine repack (held rfl) ?_
  refine repack (get_iff.mp method) ?_
  refine repack (held rfl) ?_
  refine repack (get_iff.mp value) ?_
  exact repack (held rfl) rfl

def finishObject (h : Store) := (h.allocate (receiver 0)).2
theorem returns (h : Store) (self : Nat) :
    (finishObject h).node h.nodes.length = some (receiver 0) ∧
    Classes.Derived.finish (some self) (.returned (.object h.nodes.length)) = .object h.nodes.length :=
  ⟨h.node_allocate _,rfl⟩

end JsProof.Test262.SmSuperDelete
