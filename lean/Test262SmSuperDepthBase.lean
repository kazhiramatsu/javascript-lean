import Test262SmSuperDepthRead

/-!
The function constructor exists before the class declarations. Its writable prototype can be redirected independently emptyHome the constructor's own parent. Keep both prototype and constructor links.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmSuperDepth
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
open SmSuperHome (Creates creates putMethod)
open SmSuperDelete (ctor superCall method same endCheck)
open SmSuperDispatch (number)
open SmSuperSpread (cls)
open SmTargetCall (loopHead counter)
open SmSuperHome (construct dispatch)
def proto := key "prototype"
def testKey := key "testChain"
def emptyHome (p c : Nat) := TargetSuper.proto (some p) c
def home (p c m : Nat) := putMethod (emptyHome p c) "testChain" m
def install (h : Store) (p c parent : Nat) (name : String) :=
  stack h [home p (c+1) (c+2),TargetSuper.constructor name 0 parent c,fn 1 "testChain" 0]

def start := (FunctionNew.ordinary FunctionNew.start "bootlegMiddle" 0).2
def base0 := TargetSuper.fresh TargetSuper.origin "base" 0 start
def base := install start 0 6 1 "base"
def middle0 := TargetSuper.fresh ⟨7,some 6⟩ "middle" 0 base
def middle := install base 6 9 7 "middle"
def derived0 := TargetSuper.fresh ⟨10,some 9⟩ "derived" 0 middle
def derived := install middle 9 12 10 "derived"
def born := enter derived 12

def bornStage (h : Store) (i p : Nat) :=
  h.setNode i ((SmSuperDelete.receiver p).put (key "middleCalled") (.fresh (flag true)))
def secondStage (h : Store) (i p : Nat) :=
  let o := (SmSuperDelete.receiver p).put (key "middleCalled") (.fresh (flag true))
  (bornStage h i p).setNode i (o.put (key "baseCalled") (.fresh (flag true)))

def complete := secondStage born 15 12
def routed := complete.setNode 5 ((FunctionNew.ordinaryFunction "bootlegMiddle" 0 4).put
  proto (.data (.object 9) true false false))
def anonymous0 := TargetSuper.fresh ⟨5,some 9⟩ "" 0 routed
def anonymous := install routed 9 16 5 ""
def second := enter anonymous 16
def finishBoth := secondStage second 19 16

def root (v : Text) := (home 0 7 8).put (key "x") (.fresh (.primitive (.text v)))
def seeded (v : Text) := finishBoth.setNode 6 (root v)

def Invokes (h : Store) (i p n : Nat) (t : Store) :=
  TargetSuper.Ran i p (TargetSuper.args []) (TargetSuper.build TargetSuper.noBody)
    n ⟨h,none⟩ (.normal h.nodes.length,⟨t,some h.nodes.length⟩)

structure Setup : Prop where
  function : start.node 5 = some (FunctionNew.ordinaryFunction "bootlegMiddle" 0 4)
  initial : Finds start 5 "prototype" 4 1
  root : Creates base0 6 (emptyHome 0 7) "testChain" 0 base
  parent : TargetSuper.extendsFrom base 7 6
  bornLayer : Creates middle0 9 (emptyHome 6 10) "testChain" 0 middle
  parent2 : TargetSuper.extendsFrom middle 10 9
  secondLayer : Creates derived0 12 (emptyHome 9 13) "testChain" 0 derived
  inner : Invokes derived 10 7 13 born
  outer : TargetSuper.Ran 13 10 (TargetSuper.args [])
    (TargetSuper.explicit 10 7 (TargetSuper.build TargetSuper.noBody) []) 13 ⟨derived,none⟩
      (.normal 15,⟨born,some 15⟩)
  target : FunctionNew.Base.Constructed deny FunctionNew.noop 0 13 derived.nodes.length derived
    (.normal (.object 15),born)
  allocated : born.node 15 = some (SmSuperDelete.receiver 12)

theorem setup : Setup :=
  ⟨rfl,get_iff.mpr rfl,creates rfl rfl rfl rfl,TargetSuper.heritage rfl,
    creates rfl rfl rfl rfl,TargetSuper.heritage rfl,creates rfl rfl rfl rfl,
    TargetSuper.super_enter rfl rfl rfl rfl,
    TargetSuper.super_enter rfl rfl rfl (TargetSuper.explicit_done
      (TargetSuper.super_enter rfl rfl rfl rfl) []),
    FunctionNew.Base.construct_iff.mp rfl,rfl⟩

structure Rerouted : Prop where
  source : Finds complete 10 "prototype" 9 1
  assigned : Objects.Set deny complete 5 proto (.object 9) (.object 5) 1 (.normal true,routed)
  remains : routed.node 4 = some (FunctionNew.ordinaryPrototype 5)
  constructAncestor : TargetSuper.extendsFrom routed 5 9
  attach : Creates anonymous0 16 (emptyHome 9 17) "testChain" 0 anonymous
  short : Invokes anonymous 17 5 17 second
  target : FunctionNew.Base.Constructed deny FunctionNew.noop 0 17 anonymous.nodes.length anonymous
      (.normal (.object 19),second)
  fresh : second.node 19 = some (SmSuperDelete.receiver 16)
  skip : second.node 17 = some (TargetSuper.constructor "" 0 5 16)
  aliasMethod : Finds second 16 "testChain" 18 1
  aliasCtor : Finds second 9 "constructor" 10 1

theorem rerouted : Rerouted :=
  ⟨get_iff.mpr rfl,set_iff.mpr rfl,rfl,TargetSuper.heritage rfl,creates rfl rfl rfl rfl,
    TargetSuper.super_enter rfl rfl rfl rfl,FunctionNew.Base.construct_iff.mp rfl,
    rfl,rfl,get_iff.mpr rfl,get_iff.mpr rfl⟩

theorem seed (v : Text) : Finds finishBoth 7 "prototype" 6 1 ∧
    Objects.Set deny finishBoth 6 (key "x") (.primitive (.text v)) (.object 6) 2
      (.normal true,seeded v) := ⟨get_iff.mpr rfl,set_iff.mpr rfl⟩

end JsProof.Test262.SmSuperDepth
