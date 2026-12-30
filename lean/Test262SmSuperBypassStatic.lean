import Test262SmSuperBypassTags

/-!
The static home is the child constructor. Preserve thrown shadow paths as controls. The inherited method writes to the child, the actual descriptor is materialized, then the base getter receives that same constructor.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmSuperBypass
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

namespace Static
def accessor := key "accessor"
def prop (i : Nat) := Descriptor.accessor (some i) none false true
def getter := fn 1 "get accessor" 0
def root := TargetSuper.proto (some 0) 7
def c0 := TargetSuper.constructor "base" 0 1 6
def c1 := putMethod c0 "found" 8
def c2 := c1.put accessor (prop 9)
def f1 := fn 1 "found" 0
def initial := TargetSuper.fresh TargetSuper.origin "base" 0 start
def method := stack start [root,c1,f1]
def get := stack start [root,c2,f1,getter]
def base := stack start [putMethod root "notFound" 10,c2,f1,getter,fn 1 "notFound" 0]
def home := TargetSuper.proto (some 6) 12
def h0 := TargetSuper.constructor "derived" 0 7 11
def h1 := putMethod h0 "found" 13
def h2 := h1.put accessor (prop 14)
def h3 := putMethod h2 "test" 15
def layout (c : Object) (fs : List Object) := stack base ([home,c] ++ fs)
def fn1 := layout h1 [f1]
def fn2 := layout h2 [f1,getter]
def ready := layout h3 [f1,getter,fn 1 "test" 0]

structure Built : Prop where
  member : Creates initial 7 c0 "found" 0 method
  getter : ClassDefinition.Defined (method.allocate Static.getter).2 7 accessor (prop 9) get
  instanceSide : Creates get 6 root "notFound" 0 base
  derived : SmSuperSpread.Defined 7 base "derived" 0 (layout h0 [])
  shadow : Creates (layout h0 []) 12 h0 "found" 0 fn1
  other : ClassDefinition.Defined (fn1.allocate Static.getter).2 12 accessor (prop 14) fn2
  test : Creates fn2 12 h2 "test" 0 ready

theorem built : Built :=
  ⟨creates rfl rfl rfl rfl,ClassDefinition.install_iff.mp rfl,creates rfl rfl rfl rfl,
    ⟨rfl,rfl⟩,creates rfl rfl rfl rfl,ClassDefinition.install_iff.mp rfl,creates rfl rfl rfl rfl⟩

def target := key "foundCalled"
def mark (p : StaticData) := Descriptor.fresh (flag p.flag)
def stored (p : StaticData) := ready.setNode 12 (h3.put target (mark p))
def descriptor (p : StaticData) := ((stored p).allocate (IntrinsicOwn.materialize 0 (mark p))).2
def recv := Value.object 12
def calls (p : StaticData) : Calls Unit := fun f x args h =>
  match f,x,args with
  | 9,.object 12,[] => (.normal (num p.getter),h)
  | 14,_,[] => (.throwValue (text p.getterPoison),h)
  | _,_,_ => (.typeError,h)
def ops (p : StaticData) := {hooks with calls:=calls p}
def invoke (p : StaticData) (h : Store) (f x : V) : Option (Outcome Unit V) := do
  match f,x with
  | .object 8,.object id =>
    let (.normal true,t) ← Objects.set (calls p) h id target (flag p.flag) x 4 | none
    pure (.normal .undef,t)
  | .object 13,_ => pure (.throwValue (text p.poison),h)
  | _,_ => none

structure Trace (p : StaticData) : Prop where
  setup : Built
  entry : Finds ready 12 "test" 15 1
  existsOnProto : Finds ready 6 "notFound" 10 1
  absent : SuperRef.evaluate (ops p) 12 (constant recv) (constant (str "notFound")) ready =
    some (.normal .undef,ready)
  ordinary : Finds ready 12 "found" 13 1
  wouldThrow : invoke p ready (.object 13) recv = some (.throwValue (text p.poison),ready)
  call : SuperRef.call (ops p) 12 (constant recv) (constant (str "found")) (invoke p) ready =
    some (.normal .undef,stored p)
  noBaseWrite : (stored p).node 7 = some c2 ∧ c2.own target = none
  query : IntrinsicOwn.getOwnDescriptor (stored p) 12 0 target =
    some (.normal (.object 16),descriptor p)
  fresh : IntrinsicOwn.Fresh (stored p) (descriptor p) 0 16 (mark p)
  checked : Get deny (descriptor p) 16 (key "value") (.object 16) 1
    (.normal (flag p.flag),descriptor p)
  poisoned : Get (calls p) (descriptor p) 12 accessor recv 1
    (.throwValue (text p.getterPoison),descriptor p)
  getter : Get (calls p) (descriptor p) 7 accessor recv 1 (.normal (num p.getter),descriptor p)
  read : SuperRef.evaluate (ops p) 12 (constant recv) (constant (str "accessor")) (descriptor p) =
    some (.normal (num p.getter),descriptor p)

theorem trace (p : StaticData) : Trace p :=
  ⟨built,get_iff.mpr rfl,get_iff.mpr rfl,rfl,get_iff.mpr rfl,rfl,rfl,⟨rfl,rfl⟩,rfl,
    IntrinsicOwn.created _ _ _,get_iff.mpr rfl,get_iff.mpr rfl,get_iff.mpr rfl,rfl⟩

end Static

end JsProof.Test262.SmSuperBypass
