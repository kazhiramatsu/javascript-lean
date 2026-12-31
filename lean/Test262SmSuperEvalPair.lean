import Test262SmSuperEvalContext

/-!
Allocate two accessor pairs as successive getter and setter definitions. The derived pair and method shadow the inherited bodies used by super.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmSuperEval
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

namespace Drive

def base0 := TargetSuper.proto (some 0) 9
def base1 := putMethod base0 "method" 10
def base2 := base1.put (key "prop") (.accessor (some 11) none false true)
def base3 := base2.put (key "prop") (.accessor (some 11) (some 12) false true)

def root := TargetSuper.fresh TargetSuper.origin "base" 0 SmSuperSpread.initial
def origin (o : Object) (fs : List Object) :=
  stack SmSuperSpread.initial ([o,TargetSuper.constructor "base" 0 1 8] ++ fs)
def fn1 := fn 1 "method" 3
def fn2 := fn 1 "get prop" 0
def fn3 := fn 1 "set prop" 1
def b1 := origin base1 [fn1]
def b2 := origin base2 [fn1,fn2]
def parent := origin base3 [fn1,fn2,fn3]

def h0 := TargetSuper.proto (some 8) 14
def h1 := putMethod h0 "method" 15
def h2 := h1.put (key "prop") (.accessor (some 16) none false true)
def h3 := h2.put (key "prop") (.accessor (some 16) (some 17) false true)
def layout (o : Object) (fs : List Object) := stack parent ([o,TargetSuper.constructor "derived" 0 9 13] ++ fs)
def decl := layout h0 []
def m0 := fn 1 "method" 0
def d1 := layout h1 [m0]
def d2 := layout h2 [m0,fn2]
def d3 := layout h3 [m0,fn2,fn3]
def h4 := putMethod h3 "test" 18
def d4 := layout h4 [m0,fn2,fn3,fn 1 "test" 0]
def h5 := putMethod h4 "testInEval" 19
def d5 := layout h5 [m0,fn2,fn3,fn 1 "test" 0,fn 1 "testInEval" 0]
def h6 := putMethod h5 "testInArrow" 20
def d6 := layout h6 [m0,fn2,fn3,fn 1 "test" 0,fn 1 "testInEval" 0,fn 1 "testInArrow" 0]
def h7 := putMethod h6 "reset" 21
def d7 := layout h7 [m0,fn2,fn3,fn 1 "test" 0,fn 1 "testInEval" 0,fn 1 "testInArrow" 0,fn 1 "reset" 0]
def h8 := putMethod h7 "asserts" 22
def d8 := layout h8 [m0,fn2,fn3,fn 1 "test" 0,fn 1 "testInEval" 0,fn 1 "testInArrow" 0,fn 1 "reset" 0,fn 1 "asserts" 0]

abbrev ready := d8
def fresh := SmSuperDelete.receiver 13
def held (o : Object) (extra : List Object) := stack ready (o::extra)
def initial := held fresh []

structure Built : Prop where
  method : Creates root 8 base0 "method" 3 b1
  get : ClassDefinition.Defined (b1.allocate fn2).2 8 (key "prop")
    (.accessor (some 11) none false true) b2
  set : ClassDefinition.Defined (b2.allocate fn3).2 8 (key "prop")
    (.accessor (some 11) (some 12) false true) parent
  inheritance : SmSuperSpread.Defined 9 parent "derived" 0 decl
  rejectsMethod : Creates decl 13 h0 "method" 0 d1
  rejectsRead : ClassDefinition.Defined (d1.allocate fn2).2 13 (key "prop")
    (.accessor (some 16) none false true) d2
  rejectsWrite : ClassDefinition.Defined (d2.allocate fn3).2 13 (key "prop")
    (.accessor (some 16) (some 17) false true) d3
  install0 : Creates d3 13 h3 "test" 0 d4
  install1 : Creates d4 13 h4 "testInEval" 0 d5
  install2 : Creates d5 13 h5 "testInArrow" 0 d6
  install3 : Creates d6 13 h6 "reset" 0 d7
  install4 : Creates d7 13 h7 "asserts" 0 d8
  construct : SmSuperHome.Constructed 9 14 ready initial

theorem built : Built :=
  ⟨creates rfl rfl rfl rfl,ClassDefinition.install_iff.mp rfl,ClassDefinition.install_iff.mp rfl,
    ⟨rfl,rfl⟩,creates rfl rfl rfl rfl,ClassDefinition.install_iff.mp rfl,ClassDefinition.install_iff.mp rfl,
    creates rfl rfl rfl rfl,creates rfl rfl rfl rfl,creates rfl rfl rfl rfl,
    creates rfl rfl rfl rfl,creates rfl rfl rfl rfl,SmSuperHome.construct (name:="derived") (proto:=13) rfl rfl⟩

end Drive

end JsProof.Test262.SmSuperEval
