import Test262SmSuperHomeMethod

/-!
One method object moves to an unrelated object. Another is invoked via Function.prototype.call. The arrow recovers the outer method environment.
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

def caller := FunctionNew.functionParent.put (key "call") (.data (.object 10) true false true)
def start := ((SmArrayTarget.start.setNode 1 caller).allocate (fn 1 "call" 1)).2

def firstClass := TargetSuper.fresh TargetSuper.origin "base" 0 start
def root0 := TargetSuper.proto (some 0) 12
def root := putMethod root0 "test" 13
def layout (o : Object) (xs : List Object) := stack start
  ([root,TargetSuper.constructor "base" 0 1 11,fn 1 "test" 1,o,
    TargetSuper.constructor "derived" 0 12 14] ++ xs)

def base := stack start [root,TargetSuper.constructor "base" 0 1 11,fn 1 "test" 1]
def h0 := TargetSuper.proto (some 11) 15
def h1 := putMethod h0 "test" 16
def h2 := putMethod h1 "testArrow" 17
def h3 := putMethod h2 "testCPN" 18
def decl := layout h0 []
def method := fn 1 "test" 1
def arrowMethod := fn 1 "testArrow" 0
def computed := fn 1 "testCPN" 1
def named := layout h1 [method]
def arrows := layout h2 [method,arrowMethod]
def complete := layout h3 [method,arrowMethod,computed]
def active := enter complete 14
def moved : Object := {prototype:=some 0,properties:=[(key "test",.fresh (.object 16))]}
def copied := (active.allocate moved).2
def again := (copied.allocate (receiver 0)).2
def captured := (again.allocate (fn 1 "" 0)).2
def owner : Scope := ⟨14,19,true⟩

structure Built : Prop where
  original : Creates firstClass 11 root0 "test" 1 base
  selected : TargetSuper.extendsFrom base 12 11
  extendsBase : SmSuperSpread.Defined 12 base "derived" 0 decl
  inherits : Creates decl 14 h0 "test" 1 named
  returns : Creates named 14 h1 "testArrow" 0 arrows
  cpn : Creates arrows 14 h2 "testCPN" 1 complete
  run : Constructed 12 15 complete active
  receiverObject : active.node 19 = some (receiver 14)
  first : Finds active 19 "test" 16 2
  second : Finds active 19 "testCPN" 18 2
  source : Finds active 19 "test" 16 2
  cloned : Finds copied 20 "test" 16 1
  originalSlot : Finds copied 19 "test" 16 2
  another : again.node 21 = some (receiver 0)
  called : Finds again 19 "test" 16 2
  callIntrinsic : Finds again 16 "call" 10 2
  scope : Finds again 19 "testArrow" 17 2
  closure : captured.node 22 = some (fn 1 "" 0)
  lexical : FoundMethod owner [.arrow,.method owner]

theorem built : Built :=
  ⟨creates rfl rfl rfl rfl,TargetSuper.heritage rfl,⟨rfl,rfl⟩,
    creates rfl rfl rfl rfl,creates rfl rfl rfl rfl,creates rfl rfl rfl rfl,
    construct (name:="derived") (proto:=14) rfl rfl,
    rfl,get_iff.mpr rfl,get_iff.mpr rfl,get_iff.mpr rfl,get_iff.mpr rfl,
    get_iff.mpr rfl,rfl,get_iff.mpr rfl,get_iff.mpr rfl,get_iff.mpr rfl,
    rfl,.lexical .here⟩

end JsProof.Test262.SmSuperHome
