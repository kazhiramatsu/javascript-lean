import Test262SmSuperDeleteRealm
import Test262SmSuperSpreadCtor

/-!
A shared class pair and a new derived instance. The counter is observed before the superclass call, afterwards, and after removing the prototype link.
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

def Finds (h : Store) (i : Nat) (name : String) (n depth : Nat) :=
  Get deny h i (key name) (.object i) depth (.normal (.object n),h)

def Finished (h : Store) (self : Nat) :=
  (finishObject h).node h.nodes.length = some (receiver 0) ∧
  Classes.Derived.finish (some self) (.returned (.object h.nodes.length)) = .object h.nodes.length

def Called (h : Store) (slot object fn home self : Nat) (base : Option Nat) :=
  Probe h slot object fn ∧
  Raised true h home (.object self) (constant (.object object)) (.object object) base h ∧
  Seen (after h) slot 0

theorem called {h : Store} {slot object fn home self : Nat} {base : Option Nat} {o : Object}
    (slotHit : h.node slot = some (counter 0))
    (keyHit : h.node object = some (keyObject fn))
    (hit : h.node home = some o) (link : o.prototype = base)
    (ready : h.node 5 = some referenceProto) : Called h slot object fn home self base :=
  ⟨probe slotHit keyHit,raised _ _ rfl hit link ready,
   ⟨_,.own (Heap.allocate_preserves slotHit _) rfl,.data⟩⟩

def layout (x y : String) (o : Object) (rest : List Object) :=
  stack intrinsic (TargetSuper.proto (some 0) 8 :: TargetSuper.constructor x 0 1 7 :: o ::
                   TargetSuper.constructor y 0 8 9 :: rest)

namespace Elem
def init (x y : String) := install (pair x y) 9 home "testDeleteElem"
def methodHome := home.put (key "testDeleteElem") (ClassDefinition.method 11)
def both (x y z : String) := layout x y methodHome
  [fn 1 "testDeleteElem" 0,TargetSuper.proto (some 7) 13,TargetSuper.constructor z 0 8 12]
def first (x y z : String) := enter (both x y z) 9
def start (x y z : String) := block (first x y z)
def pre (x y z : String) := stack (both x y z)
  [receiver 9,counter 0,keyObject 17,fn 1 "toString" 0,error,counter 0,keyObject 21,fn 1 "toString" 0]
def bound (x y z : String) := enter (after (pre x y z)) 12
def detached (x y z : String) := (after (bound x y z)).setNode 12 (TargetSuper.proto none 13)

structure Trace (x y z : String) : Prop where
  extendsFirst : SmSuperSpread.Defined 8 (base x) y 0 (pair x y)
  method : Installed (pair x y) 9 home "testDeleteElem"
  extendsOther : SmSuperSpread.Defined 8 (init x y) z 0 (both x y z)
  enterFirst : Invokes (both x y z) 10 9
  lookup : Finds (first x y z) 14 "testDeleteElem" 11 2
  firstCheck : Called (start x y z) 15 16 17 9 14 (some 7)
  allocated : block (after (start x y z)) = pre x y z
  secondProbe : Probe (pre x y z) 19 20 21
  uninitialized : Unbound (pre x y z) 12
  secondCheck : Seen (after (pre x y z)) 19 0
  superCall : Invokes (after (pre x y z)) 13 12
  thirdCheck : Called (bound x y z) 19 20 21 12 23 (some 7)
  readPrototype : Finds (after (bound x y z)) 13 "prototype" 12 1
  change : Changed (after (bound x y z)) 12 none (detached x y z)
  fourthCheck : Called (detached x y z) 19 20 21 12 23 none
  result : Finished (after (detached x y z)) 23

set_option maxHeartbeats 800000 in
theorem executes (x y z : String) : Trace x y z :=
  ⟨⟨rfl,rfl⟩,installed rfl rfl rfl,⟨rfl,rfl⟩,invokes (x:=y) rfl,get_iff.mpr rfl,
   called (o:=home.put (key "testDeleteElem") (ClassDefinition.method 11)) rfl rfl rfl rfl rfl,
   rfl,probe rfl rfl,unbound rfl _,get_iff.mpr rfl,invokes (x:=z) rfl,
   called (o:=TargetSuper.proto (some 7) 13) rfl rfl rfl rfl rfl,
   get_iff.mpr rfl,SmSuperDispatch.update_iff.mp rfl,
   called (o:=TargetSuper.proto none 13) rfl rfl rfl rfl rfl,returns _ _⟩

end Elem

end JsProof.Test262.SmSuperDelete
