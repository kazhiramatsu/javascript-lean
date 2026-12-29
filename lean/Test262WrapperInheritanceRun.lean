import Test262WrapperInheritanceOwn

set_option backward.match.sparseCases false
namespace JsProof.Test262.WrapperInheritance
open Objects
open Values (Text)
open BoxedBrand (Reads)

inductive Query where
  | freshPair (first second : Option Nat) (name : String) (own : Bool)
  | property (k : Text) (own : Bool)
  | direct (n : Option Nat)
  | constructorKey (k : Text) (length : Option Nat)
  | functionParent
  | objectParent
  deriving Repr, Lean.ToExpr

structure Program where
  wrapper : Wrapper
  query : Query
  deriving Repr, Lean.ToExpr

def check (p : Program) :=
  let w := p.wrapper
  match p.query with
  | .freshPair _ _ name own => !own && (target w name).isSome
  | .property k own => ((home w).own (.string k)).isSome && own
  | .direct _ | .functionParent | .objectParent => true
  | .constructorKey k len =>
    ((constructor w).own (.string k)).isSome && NumberSurface.lengthOK len

def Verified (p : Program) : Prop :=
  let w := p.wrapper
  Pristine w ∧ match p.query with
  | .freshPair a b name own => Pair w a b name own
  | .property k own => IntrinsicOwn.Present initial w.proto (.string k) own
  | .direct n => Direct w n
  | .constructorKey k len =>
    IntrinsicOwn.Present initial w.ctor (.string k) true ∧ Arity w len
  | .functionParent =>
    Reads initial 1 "Function" 26 ∧ Reads initial 26 "prototype" functionProto ∧
    ∀ r, Lineage.isPrototypeOf r initial (.object functionProto) (.object w.ctor) =
      some (.normal true,initial)
  | .objectParent =>
    Reads initial 1 "Object" 16 ∧ Reads initial 16 "prototype" 0 ∧
    ∀ r, Lineage.isPrototypeOf r initial (.object 0) (.object w.proto) =
      some (.normal true,initial)

theorem verified {p : Program} (ok : check p = true) : Verified p := by
  rcases p with ⟨w,q⟩
  refine ⟨pristine w,?_⟩
  cases q with
  | freshPair a b k own =>
    obtain ⟨eq,target⟩ := Bool.and_eq_true_iff.mp ok
    change (!own) = true at eq
    rw [Bool.not_eq_true'] at eq
    cases eq
    exact pair a b target
  | property k own =>
    obtain ⟨hit,yes⟩ := Bool.and_eq_true_iff.mp ok
    change own = true at yes
    cases yes
    exact ⟨_,(pristine w).protoNode,hit⟩
  | direct n => exact direct _ n
  | constructorKey k len =>
    obtain ⟨hit,size⟩ := Bool.and_eq_true_iff.mp ok
    exact ⟨⟨_,(pristine w).ctorNode,hit⟩,arity size⟩
  | functionParent => exact ⟨roots.2.2.1,roots.2.2.2,fun r => (parents w r).1⟩
  | objectParent => exact ⟨roots.1,roots.2.1,fun r => (parents w r).2⟩

end JsProof.Test262.WrapperInheritance
