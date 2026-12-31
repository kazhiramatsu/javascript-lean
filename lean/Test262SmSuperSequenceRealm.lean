import Test262SmSuperSequenceRead

/-!
Class installation and construction precede the observable tests. Ruin and reset both operate on the class prototype. Changed includes the Object.setPrototypeOf operation, not just a raw field edit.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmSuperSequence
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded V key flag num str repack fn hidden link)
open FunctionNew (Store deny)
open Compound.Property (Hooks Expression)
open SmSuperAccess (constant hooks)
open SmSuperDelete (Finds receiver enter stack)
open SmSuperHome (Creates creates putMethod)
open SmSuperDispatch (Changed update_iff number)

def initial := TargetSuper.fresh TargetSuper.origin "base" 0 SmSuperAbsent.start
def proto := TargetSuper.proto (some 0) 12
def root := putMethod proto "method" 13
def base := stack SmSuperAbsent.start [root,TargetSuper.constructor "base" 0 1 11,fn 1 "method" 0]
def layout (o : Object) (xs : List Object) := stack base
  ([o,TargetSuper.constructor "derived" 0 12 14] ++ xs)
def h0 := TargetSuper.proto (some 11) 15
def d0 := layout h0 []
def f0 := fn 1 "testElem" 0
def h1 := putMethod h0 "testElem" 16
def d1 := layout h1 [f0]
def f1 := fn 1 "testProp" 0
def h2 := putMethod h1 "testProp" 17
def d2 := layout h2 [f0,f1]
def f2 := fn 1 "testPropCallDeleted" 0
def h3 := putMethod h2 "testPropCallDeleted" 18
def d3 := layout h3 [f0,f1,f2]
def f3 := fn 1 "testElemAssign" 0
def h4 := putMethod h3 "testElemAssign" 19
def d4 := layout h4 [f0,f1,f2,f3]
def f4 := fn 1 "testAssignElemPropValChange" 0
def h5 := putMethod h4 "testAssignElemPropValChange" 20
def d5 := layout h5 [f0,f1,f2,f3,f4]
def f5 := fn 1 "testAssignProp" 0
def h6 := putMethod h5 "testAssignProp" 21
def d6 := layout h6 [f0,f1,f2,f3,f4,f5]
def f6 := fn 1 "testCompoundAssignProp" 0
def h7 := putMethod h6 "testCompoundAssignProp" 22
def d7 := layout h7 [f0,f1,f2,f3,f4,f5,f6]
abbrev ready := d7
abbrev home := h7
def nullHome := {home with prototype:=none}
def start := enter ready 14
def countKey := key "methodCalled"
def counted (n : Nat) := (receiver 14).put countKey (.fresh (num n))
def seeded := start.setNode 23 (counted 0)
def recv : V := .object 23
def self := constant recv
def got (h : Store) (field : String) (x : V) := Get deny h 23 (key field) recv 1 (.normal x,h)
def called (h : Store) (field : String) (id : Nat) := Finds h 23 field id 2

structure Setup : Prop where
  parent : Creates initial 11 proto "method" 0 base
  heritage : TargetSuper.extendsFrom base 12 11
  child : SmSuperSpread.Defined 12 base "derived" 0 d0
  slot0 : Creates d0 14 h0 "testElem" 0 d1
  slot1 : Creates d1 14 h1 "testProp" 0 d2
  slot2 : Creates d2 14 h2 "testPropCallDeleted" 0 d3
  slot3 : Creates d3 14 h3 "testElemAssign" 0 d4
  slot4 : Creates d4 14 h4 "testAssignElemPropValChange" 0 d5
  slot5 : Creates d5 14 h5 "testAssignProp" 0 d6
  slot6 : Creates d6 14 h6 "testCompoundAssignProp" 0 d7
  built : SmSuperHome.Constructed 12 15 ready start
  newObject : start.node 23 = some (receiver 14)
  initialWrite : Set deny start 23 countKey (num 0) recv 5 (.normal true,seeded)
  counter : got seeded "methodCalled" (num 0)

theorem setup : Setup :=
  ⟨creates rfl rfl rfl rfl,TargetSuper.heritage rfl,⟨rfl,rfl⟩,
    creates rfl rfl rfl rfl,creates rfl rfl rfl rfl,creates rfl rfl rfl rfl,creates rfl rfl rfl rfl,
    creates rfl rfl rfl rfl,creates rfl rfl rfl rfl,creates rfl rfl rfl rfl,
    SmSuperHome.construct (name:="derived") (proto:=14) rfl rfl,rfl,set_iff.mpr rfl,get_iff.mpr rfl⟩

def ruin (n : Nat) : Expression Unit := fun h => do
  let t ← SmSuperDispatch.update h 14 none
  pure (.normal (num n),t)

def sever (h : Store) := h.setNode 14 nullHome
def restore (h : Store) := h.setNode 14 home

structure Reset (h t : Store) : Prop where
  receiver : Finds h 15 "prototype" 14 1
  base : Finds h 12 "prototype" 11 1
  changed : Changed h 14 (some 11) t

structure Ruined (h : Store) (n : Nat) (t : Store) : Prop where
  receiver : Finds h 15 "prototype" 14 1
  changed : Changed h 14 none t
  outcome : ruin n h = some (.normal (num n),t)

end JsProof.Test262.SmSuperSequence
