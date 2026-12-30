import Test262SmSuperDeleteElem

/-!
Named and computed super deletion through class and object methods. The raw assignment mutates a local slot. The subsequent exception leaves that mutation intact, and Object.prototype.toString keeps its original identity.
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

namespace Named

def one := home.put (key "testDeleteProp") (ClassDefinition.method 11)
def two := one.put (key "testDeleteElem") (ClassDefinition.method 12)
def ctor (x y : String) := layout x y two [fn 1 "testDeleteProp" 0,fn 1 "testDeleteElem" 0]
def first (x y : String) := enter (ctor x y) 9
def temp (x y : String) := ((after (first x y)).allocate (counter 0)).2
def wrote (x y : String) (n : Nat) := stack (ctor x y) [receiver 9,error,counter n]

structure Method (x y : String) (n : Nat) : Prop where
  linked : SmSuperSpread.Defined 8 (base x) y 0 (pair x y)
  oneSlot : Installed (pair x y) 9 home "testDeleteProp"
  twoSlot : Installed (install (pair x y) 9 home "testDeleteProp") 9 one "testDeleteElem"
  installed : install (install (pair x y) 9 home "testDeleteProp") 9 one "testDeleteElem" = ctor x y
  construct : Invokes (ctor x y) 10 9
  getNamed : Finds (first x y) 13 "testDeleteProp" 11 2
  reject : Raised true (first x y) 9 (.object 13) (constant (str "prop")) (str "prop") (some 7)
    (first x y)
  getElement : Finds (after (first x y)) 13 "testDeleteElem" 12 2
  before : Seen (temp x y) 15 0
  evaluate : Raised true (temp x y) 9 (.object 13) (assign 15 n) (num n) (some 7) (wrote x y n)
  observable : Seen (after (wrote x y n)) 15 n

theorem methods (x y : String) (n : Nat) : Method x y n :=
  ⟨⟨rfl,rfl⟩,installed rfl rfl rfl,installed rfl rfl rfl,rfl,invokes (x:=y) rfl,
    get_iff.mpr rfl,raised (o:=two) _ _ rfl rfl rfl rfl,get_iff.mpr rfl,get_iff.mpr rfl,
    raised (o:=two) _ _ rfl rfl rfl rfl,get_iff.mpr rfl⟩

def literal (field : String) (i : Nat) := (receiver 0).put (key field) (.fresh (.object i))
def go (i : Nat) := literal "go" i
def thing (x y : String) (n : Nat) :=
  stack (wrote x y n) [error,go 18,fn 1 "go" 0]

structure Literal (h t : Store) (i : Nat) (name : String) (arity : Nat) : Prop where
  index : h.nodes.length = i
  installed : ClassDefinition.Defined (((h.allocate (receiver 0)).2.allocate (fn 1 name arity)).2)
    i (key name) (.fresh (.object (i+1))) t

theorem creates (h : Store) (name : String) (arity : Nat) :
    Literal h (stack h [literal name (h.nodes.length+1),fn 1 name arity]) h.nodes.length name arity := by
  refine ⟨rfl,?_⟩
  have e : ((((h.allocate (receiver 0)).2.allocate (fn 1 name arity)).2).setNode h.nodes.length
      (literal name (h.nodes.length+1))) =
      stack h [literal name (h.nodes.length+1),fn 1 name arity] := by
    unfold Heap.allocate Heap.setNode stack
    rw [List.append_assoc,List.set_append_right _ _ (Nat.le_refl h.nodes.length),Nat.sub_self]
    rfl
  rw [← e]
  exact ClassDefinition.creates (Heap.allocate_preserves (h.node_allocate _) _) rfl rfl

def Saved (h : Store) := Finds h 2 "prototype" 0 1 ∧ Finds h 0 "toString" 4 1

structure Preserved (strict : Bool) (x y : String) (n : Nat) : Prop where
  allocation : Literal (after (wrote x y n)) (thing x y n) 17 "go" 0
  initial : Saved (thing x y n)
  lookup : Finds (thing x y n) 17 "go" 18 1
  reject : Raised strict (thing x y n) 17 (.object 17) (constant (str "toString")) (str "toString")
    (some 0) (thing x y n)
  final : Saved (after (thing x y n))

theorem saved (strict : Bool) (x y : String) (n : Nat) : Preserved strict x y n :=
  ⟨creates _ _ _,⟨get_iff.mpr rfl,get_iff.mpr rfl⟩,get_iff.mpr rfl,
   raised (o:=go 18) _ _ rfl rfl rfl rfl,⟨get_iff.mpr rfl,get_iff.mpr rfl⟩⟩
end Named

end JsProof.Test262.SmSuperDelete
