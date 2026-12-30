import Test262SmSuperHomeReceivers

/-!
Each iteration allocates a fresh home at the same class expression. Look up push before invoking super, then append the actual result. The two closures return distinct source positions even when their text happens to agree.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmSuperHome
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded V key flag num str repack fn hidden link)
open FunctionNew (Store deny)
open SuperMethod (Scope Environment seek FoundMethod)
open Compound.Property (Hooks Expression)
open SmSuperAccess (constant hooks)
open SmSuperDelete (Finds receiver enter stack)
open Objects.Iteration

namespace Loop
open SmSuperPattern (empty one two Pushed pushFirst pushSecond)

def literal (x y : V) := (Arrays.literal (some 4) [some x,some y]).getD {}

def zero := fn 1 "test" 0
def rootMethod (i : Nat) := putMethod (TargetSuper.proto (some 0) (i+1)) "test" (i+2)
def firstClass := TargetSuper.fresh TargetSuper.origin "base1" 0 captured
def first := stack captured [rootMethod 23,TargetSuper.constructor "base1" 0 1 23,zero]
def secondClass := TargetSuper.fresh TargetSuper.origin "base2" 0 first
def second := stack first [rootMethod 26,TargetSuper.constructor "base2" 0 1 26,zero]

def allocated := (second.allocate empty).2
def parentArray := (allocated.allocate (literal (.object 24) (.object 27))).2
def before := (parentArray.allocate SmSuperSpread.iterator).2
def cursor (h : Store) (i : Nat) : Indexed.World Unit := ⟨h,⟨some 30,.value,i⟩⟩
def emitted (h : Store) (i c : Nat) :=
  Indexed.emit SmSuperSpread.layout (cursor h (i+1)) (.object c) false
def next (h : Store) (i c : Nat) := (emitted h i c).2.heap
def endOf (h : Store) := Indexed.finish SmSuperSpread.layout (Indexed.stopped (cursor h 2))
def sub (h : Store) (parent : Nat) := TargetSuper.fresh ⟨parent,some (parent-1)⟩ "" 0 h
def shape (ctor base : Nat) := putMethod (TargetSuper.proto (some base) ctor) "test" (ctor+1)
def prepared (h : Store) (ctor parent : Nat) := stack h
  [shape ctor (parent-1),TargetSuper.constructor "" 0 parent (ctor-1),zero]
def activated (h : Store) (ctor parent : Nat) := enter (prepared h ctor parent) (ctor-1)

def x (p : Program) := text p.first
def y (p : Program) := text p.second
def called := activated (next before 0 24) 34 24
def interim (p : Program) := called.setNode 29 (one (x p))
def again (p : Program) := activated (next (interim p) 1 27) 39 27
def done (p : Program) := (again p).setNode 29 (two (x p) (y p))

def invoke (p : Program) (h : Store) (fn _recv : V) : Option (Outcome Unit V) :=
  match fn with
  | .object 25 => some (.normal (x p),h)
  | .object 28 => some (.normal (y p),h)
  | _ => none

structure Body (p : Program) (i parent ctor : Nat) (v : V) (o : Object) (h t : Store) : Prop where
  selected : TargetSuper.extendsFrom h parent (parent-1)
  fresh : SmSuperSpread.Defined parent h "" 0 (sub h parent)
  home : h.nodes.length = ctor-1
  method : Creates (sub h parent) (ctor-1) (TargetSuper.proto (some (parent-1)) ctor)
    "test" 0 (prepared h ctor parent)
  constructed : Constructed parent ctor (prepared h ctor parent) (activated h ctor parent)
  called : Finds (activated h ctor parent) (ctor+2) "test" (ctor+1) 2
  lookup : Finds (activated h ctor parent) 29 "push" 9 2
  inherited : Dispatch (activated h ctor parent) (ctor-1) (parent-1) "test" (parent+1)
    (.object (ctor+2))
  actual : SuperRef.call hooks (ctor-1) (constant (.object (ctor+2))) (constant (str "test"))
    (invoke p) (activated h ctor parent) = some (.normal v,activated h ctor parent)
  push : Pushed (activated h ctor parent) 29 i v o t

theorem earlier (p : Program) : Body p 0 24 34 (x p) empty (next before 0 24) (interim p) := by
  have d : Dispatch called 33 23 "test" 25 (.object 36) :=
    dispatch (o:=shape 34 23) (a:=rootMethod 23) rfl rfl rfl rfl _
  exact ⟨TargetSuper.heritage rfl,⟨rfl,rfl⟩,rfl,creates rfl rfl rfl rfl,
    construct (name:="") (proto:=33) rfl rfl,get_iff.mpr rfl,get_iff.mpr rfl,d,
    Dispatch.call d (invoke p),pushFirst ⟨rfl,rfl,rfl⟩ _⟩

theorem later (p : Program) : Body p 1 27 39 (y p) (one (x p))
    (next (interim p) 1 27) (done p) := by
  have d : Dispatch (again p) 38 26 "test" 28 (.object 41) :=
    dispatch (o:=shape 39 26) (a:=rootMethod 26) rfl rfl rfl rfl _
  exact ⟨TargetSuper.heritage rfl,⟨rfl,rfl⟩,rfl,creates rfl rfl rfl rfl,
    construct (name:="") (proto:=38) rfl rfl,get_iff.mpr rfl,get_iff.mpr rfl,d,
    Dispatch.call d (invoke p),pushSecond ⟨rfl,rfl,rfl⟩ _⟩

end Loop

end JsProof.Test262.SmSuperHome
