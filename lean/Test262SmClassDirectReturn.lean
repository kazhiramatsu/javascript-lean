import Test262SmClassDirectDenied

/-!
An implicit derived constructor forwards newTarget. An explicit object return overrides the receiver for base classes and bypasses the uninitialized receiver check for derived classes.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmClassDirect
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)

open SmIntrinsicError (Checked Ready)
open FunctionNew (Store deny)
open TargetSuper (State Build)

open SmIntrinsicError (next)
open TryCatch (World)

open SmSuperSpread (cls)

open SmSuperDispatch (number)

open CallTarget (Frame getNewTarget)

open Proxies
open GeneratorMeta (fn hidden link)
open Assign (lengthKey indexKey)

open SmSuperDispatch (Invoked)
open ClassDefinition (Parent)


def implicitPlan : SmSuperDispatch.Plan :=
  ⟨7,fun i => if i = 5 then some true else none,TargetSuper.build TargetSuper.noBody⟩

def born (a b : String) := ((rootPair a b).allocate {prototype:=some 6}).2

structure Forwarded (a b : String) : Prop where
  selected : TargetSuper.extendsFrom (first a) 5 4
  invoke : Invoked implicitPlan .implicit [] 7 ⟨rootPair a b,none⟩ (.normal 8,⟨born a b,none⟩)
  allocated : (rootPair a b).node 8 = none ∧ (born a b).node 8 = some {prototype:=some 6}
  link : Get deny (born a b) 8 (key "constructor") (.object 8) 2 (.normal (.object 7),born a b)
  read : Get deny (born a b) 7 (key "name") (.object 7) 1 (.normal (str b),born a b)

theorem derived_name (a b : String) : Forwarded a b := by
  have found : SmSuperDispatch.Resolves implicitPlan ⟨rootPair a b,none⟩ 5 true :=
    ⟨_,rfl,rfl,rfl⟩
  exact ⟨TargetSuper.heritage rfl,SmSuperDispatch.forwards found rfl .implicit,
    ⟨rfl,rfl⟩,get_iff.mpr rfl,get_iff.mpr rfl⟩

def object : Object := {prototype:=some 0}

def returnsObject : FunctionNew.Base.Body Unit := fun _ h =>
  some (.normal (.object h.nodes.length),(h.allocate object).2)

def has : HasInstance.Ops Unit where
  callable _ i := decide (i = 5 ∨ i = 11)
  target _ _ := none
  delegate _ _ _ := none
  prototype := TargetSuper.inherited
  walk := HasInstance.ordinaryWalk

def returnedBase (a : String) :=
  (((first a).allocate {prototype:=some 4}).2.allocate object).2
def anonymous (a : String) := add (returnedBase a) ""
def child (a b : String) := TargetSuper.fresh ⟨9,some 8⟩ b 0 (anonymous a)
def returnedChild (a b : String) := ((child a b).allocate object).2

structure Returned (a b : String) : Prop where
  base : FunctionNew.Base.Constructed deny returnsObject 0 5 1 (first a)
    (.normal (.object 7),returnedBase a)
  ignored : (returnedBase a).node 6 = some {prototype:=some 4}
  freshBase : (returnedBase a).node 7 = some object
  testBase : HasInstance.ResultOf has (returnedBase a) (.object 5) (.object 7)
    (.normal false,returnedBase a)
  contrast : HasInstance.ResultOf has (returnedBase a) (.object 5) (.object 6)
    (.normal true,returnedBase a)
  extendsAnon : TargetSuper.extendsFrom (anonymous a) 9 8
  method : (child a b).node 11 = some (TargetSuper.constructor b 0 9 10)
  initial : (CallTarget.enter 11 11 [] none).receiver = none
  allocate : (child a b).allocate object = (12,returnedChild a b)
  bypass : Classes.Derived.finish none (.returned (.object 12)) = .object 12
  noThis : Classes.Derived.finish none .normal = .exception .uninitialized
  testChild : HasInstance.ResultOf has (returnedChild a b) (.object 11) (.object 12)
    (.normal false,returnedChild a b)

theorem returned_object (a b : String) : Returned a b :=
  ⟨FunctionNew.Base.construct_iff.mp rfl,rfl,rfl,HasInstance.run_iff.mp rfl,
   HasInstance.run_iff.mp rfl,TargetSuper.heritage rfl,rfl,rfl,rfl,rfl,rfl,HasInstance.run_iff.mp rfl⟩

end JsProof.Test262.SmClassDirect
