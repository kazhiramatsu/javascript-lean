import Test262WrapperInheritanceAllocation

/-! Two `new` subexpressions in the same Script denote distinct
objects. The second still resolves the very same function object as
the prototype. The earlier private slot survives the second call. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.WrapperInheritance
open Objects
open Values (Text Number)
open BoxedBrand (State World Reads ThisValue)
open IntrinsicOwn (Present)
open PrimitiveHome (key)

def target (w : Wrapper) (name : String) : Option ObjectId :=
  match (home w).own (key name) with
  | some (.data (.object i) true false true) => some i
  | _ => none

theorem target_iff {w : Wrapper} {name : String} {fn : ObjectId} :
    target w name = some fn ↔ (home w).own (key name) = some (BoxedBrand.link fn) := by
  constructor
  · intro ok
    unfold target at ok
    split at ok
    next i h => exact Option.some.inj ok ▸ h
    next => cases ok
  · intro hit
    rw [target,hit]
    rfl

def Pair (w : Wrapper) (a b : Option Nat) (name : String) (answer : Bool) : Prop :=
  ∃ i t j u fn, create initial w (w.input a) = (i,t) ∧
    Made initial w (w.input a) i t ∧ Present t i (key name) answer ∧
    create t w (w.input b) = (j,u) ∧ Made t w (w.input b) j u ∧
    i ≠ j ∧ ThisValue w.family u.extra.slots (.object i) (w.input a) ∧
    Reads u j name fn 2 ∧ Reads u w.proto name fn

private theorem hit {o : Option ObjectId} (ok : o.isSome = true) : ∃ id, o = some id := by
  cases o with
  | some id => exact ⟨id,rfl⟩
  | none => cases ok

theorem pair {w : Wrapper} {name : String} (a b : Option Nat)
    (ok : (target w name).isSome = true) : Pair w a b name false := by
  obtain ⟨fn,hit⟩ := hit ok
  obtain ⟨i,t,first,made⟩ := constructed initial w a
  obtain ⟨j,u,second,next⟩ := constructed t w b
  have keep := next.fresh.kept _ _ (made.fresh.kept _ _ (pristine w).protoNode)
  exact ⟨i,t,j,u,fn,first,made,no_properties made _,second,next,
    (distinct made next).1,(distinct made next).2,inheritance next keep (target_iff.mp hit)⟩

def Direct (w : Wrapper) (n : Option Nat) :=
  ∃ i t, create initial w (w.input n) = (i,t) ∧ Made initial w (w.input n) i t ∧
    (∀ r, Lineage.objectGet r t (.object i) = some (.normal (.object w.proto),t)) ∧
    Reads t w.ctor "prototype" w.proto

theorem direct (w : Wrapper) (n : Option Nat) : Direct w n := by
  obtain ⟨i,t,eq,made⟩ := constructed initial w n
  refine ⟨i,t,eq,made,parent made,?_⟩
  have node := made.fresh.kept _ _ (pristine w).ctorNode
  exact fun _ => ⟨_,.own (d := .data (.object w.proto) false false false) node rfl,.data⟩

def Arity (w : Wrapper) (a : Option Nat) :=
  ∀ n, a = some n → IntrinsicOwn.Reads initial w.ctor (key "length")
    (.primitive (.number (.ofNat n)))

theorem arity {w : Wrapper} {a : Option Nat} (ok : NumberSurface.lengthOK a = true) :
    Arity w a := by
  intro n eq
  rw [eq,NumberSurface.lengthOK] at ok
  rw [show Number.ofNat n = Number.ofNat 1 from of_decide_eq_true ok]
  exact IntrinsicOwn.reads (o := constructor w) (w := false) (e := false) (c := true)
    (pristine w).ctorNode rfl

end JsProof.Test262.WrapperInheritance
