import Test262SmClassBoundDynamic

/-!
A bound function is constructible because its target is. Its metadata lacks a prototype property. Ordinary assignment of a fresh object supplies the missing class parent. Omitting that write fails heritage validation for every captured argument list.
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

-- The preceding constructor contributed no bindings or properties
-- visible through toBind. Use local identities in the acyclic projection
-- rooted at this loop's wrapper, target and newly allocated subclass.
def start := (FunctionNew.ordinary SmClassProperty.functionRealm "toBind" 0).2
def wrapper : Object := fn 1 "bound toBind" 0
def named := (start.allocate wrapper).2
def ready := (named.allocate {prototype:=some 0}).2
def wired := ready.setNode 8 (wrapper.put (key "prototype") (.fresh (.object 9)))
def child := TargetSuper.fresh ⟨8,some 9⟩ "test" 0 wired

def shell := (start.allocate {prototype:=some 1}).2
def withLength := shell.setNode 8 {prototype:=some 1,properties:=[hidden "length" (num 0)]}

theorem arity (n : Nat) : BoundMetadata.lengthValue n (num 0) = num 0 := by
  change Objects.Value.primitive (.number (BoundMetadata.arity n (.primitive (.number (.ofNat 0))))) = _
  rw [BoundMetadata.exact_length (n:=0) (by decide),Nat.zero_sub]
  rfl

theorem metadata (n : Nat) : BoundMetadata.Bound deny 7 n start (.normal 8,named) := by
  refine ⟨FunctionNew.ordinaryFunction "toBind" 0 6,rfl,?_⟩
  refine .normal (a:=num 0) (t:=shell) (BoundMetadata.length_iff.mp rfl) ?_
  refine ⟨withLength,?_,?_⟩
  · rw [arity]; exact BoundMetadata.set_iff.mp rfl
  · exact .normal (a:=str "toBind") (t:=withLength) (get_iff.mpr rfl)
      ⟨by decide,named,BoundMetadata.set_iff.mp rfl,rfl⟩

def selection := (ClassDefinition.Callable.bound .ordinary).ops 8 1 TargetSuper.inherited

structure Installed (xs : List V) : Prop where
  method : Indexed.read start 7 (key "bind") = some (.object 4)
  bound : BoundMetadata.Bound deny 7 xs.length start (.normal 8,named)
  noPrototype : Indexed.read named 8 (key "prototype") = some .undef
  fresh : named.node 9 = none ∧ ready.node 9 = some {prototype:=some 0}
  root : SmSuperOnce.Write (key "prototype") (.object 9) ready 8 wired
  gate : ClassDefinition.Constructible (.bound .ordinary)
  chosen : ClassDefinition.Selected selection wired (.object 8) (.normal ⟨8,some 9⟩,wired)
  read : Get deny wired 8 (key "prototype") (.object 8) wired.nodes.length (.normal (.object 9),wired)
  links : wired.node 10 = none ∧ wired.node 11 = none ∧
    child.node 10 = some (TargetSuper.proto (some 9) 11) ∧
    child.node 11 = some (TargetSuper.constructor "test" 0 8 10)

theorem installs (xs : List V) : Installed xs := by
  obtain ⟨a,b,c,d,_⟩ := TargetSuper.materialized ⟨8,some 9⟩ "test" 0 wired
  refine ⟨rfl,metadata _,rfl,⟨rfl,rfl⟩,SmClassHeritage.assign_iff.mp rfl,
    .bound .ordinary,?_,get_iff.mpr rfl,⟨a,b,c,d⟩⟩
  apply ClassDefinition.select_iff.mp
  exact ClassDefinition.through_get (h:=wired) (t:=wired) (v:=.object 9)
    ((ClassDefinition.gate_exact 8 1 TargetSuper.inherited).mpr (.bound .ordinary)) rfl

theorem no_wire : TargetSuper.inherited named 8 = some (.normal .undef,named) ∧
    ClassDefinition.Selected selection named (.object 8) (.typeError,named) := by
  exact ⟨rfl,ClassDefinition.select_iff.mp rfl⟩

end BoundClass

end JsProof.Test262.SmClassBound
