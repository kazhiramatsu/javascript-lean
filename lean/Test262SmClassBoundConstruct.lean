import Test262SmClassBoundParent

/-!
Implicit super construction with a bound parent. Foreign newTarget survives both dispatches. Direct construction redirects the wrapper to its target. The result has the subclass prototype, distinct from either of those functions' prototype properties.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmClassBound
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken booleanToken)
open GeneratorMeta (ascii unpack guarded V key flag num str repack fn hidden link)
open FunctionNew (Store deny)
open Objects.Iteration
open SmClassMembers (held same endCheck dataFn dataFn_iff)
open SmSuperSpread (number cls method method_iff)
open SmClassPrototype (verify verify_iff)

open SmIntrinsicError (Ready Checked next)

namespace BoundClass
open SmSuperDispatch (Plan Invoked forward_iff)

def binding (xs : List V) : BoundForward.Binding := ⟨7,.undef,xs⟩

def base : BoundForward.Build Unit := fun h i args n => do
  guard (i = 7)
  let (a,t) ← TargetSuper.build TargetSuper.noBody h i args n
  pure (.normal a,t)

def dispatch (xs : List V) : TargetSuper.Build := fun h f ys n => do
  guard (f = 8)
  let (.normal a,t) ← (binding xs).construct f .ordinary base h ys n | none
  pure (a,t)

def plan (xs : List V) : Plan := ⟨11,fun f => if f = 8 then some true else none,dispatch xs⟩
def result := (child.allocate {prototype:=some 10}).2

-- Parametrizing by the base implementation makes argument order and
-- the untouched newTarget observable independently of toBind's body.
theorem forwarded (xs ys : List V) (build : BoundForward.Build Unit) :
    (binding xs).construct 8 .ordinary build child ys 11 = build child 7 (xs ++ ys) 11 :=
  BoundForward.foreign (binding xs) .ordinary .ordinary build child ys (by decide : 11 ≠ 8)

theorem self (xs ys : List V) (build : BoundForward.Build Unit) :
    (binding xs).construct 8 .ordinary build child ys 8 = build child 7 (xs ++ ys) 7 :=
  BoundForward.self (binding xs) 8 .ordinary .ordinary build child ys

structure Used (xs ys : List V) : Prop where
  wrapper : Installed xs
  dispatches : Invoked (plan xs) .implicit ys 11 ⟨child,none⟩ (.normal 12,⟨result,none⟩)
  bound : ∀ build : BoundForward.Build Unit, (binding xs).construct 8 .ordinary build child ys 11 =
    build child 7 (xs ++ ys) 11
  called : base child 7 (xs ++ ys) 11 = some (.normal 12,result)
  allocates : FunctionNew.Base.Constructed deny FunctionNew.noop 0 11 child.nodes.length
    child (.normal (.object 12),result)
  fresh : child.node 12 = none ∧ result.node 12 = some {prototype:=some 10}
  lhs : ∀ r : Boxing.Realm Unit,
    Lineage.objectGet r result (.object 12) = some (.normal (.object 10),result)
  rhs : Indexed.read result 11 (key "prototype") = some (.object 10)
  different : Indexed.read result 8 (key "prototype") = some (.object 9) ∧
    Indexed.read result 7 (key "prototype") = some (.object 6)

theorem used (xs ys : List V) : Used xs ys :=
  ⟨installs _,forward_iff.mp rfl,forwarded _ _,rfl,FunctionNew.Base.construct_iff.mp rfl,
    ⟨rfl,rfl⟩,fun _ => rfl,rfl,⟨rfl,rfl⟩⟩

end BoundClass

end JsProof.Test262.SmClassBound
