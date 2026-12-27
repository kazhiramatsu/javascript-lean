import Test262SuperErrorsFreeze

/-!
The inner catch observes an uninitialized this. Catching the first
ReferenceError does not initialize this, so fall-through raises a new
ReferenceError, consumed by the outer catch.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.SuperErrors
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State put)
open AssignmentProperty (Layout declare)
open CompoundAccess (plain constant)
open Objects.Compound.Property (Expression Hooks)
open SuperMethod (Host Scope Name)
open JsProof.Test262.Runtime (Lexeme)
open Classes.Derived (finish)
open CompoundEnv (referenceError)

def child := declare initial (some Delete.objectLayout)

def finishDerived (h : World) : Option (Outcome State V) := do
  let binding ← match ObjectBox.lookup h Delete.thisName with
    | none => some none
    | some (.object id) => some (some id)
    | _ => none
  match finish binding .normal with
  | .object id => return (.normal (.object id),h)
  | .exception .uninitialized => return (.throwValue (referenceError h).1,(referenceError h).2)
  | _ => none

def evaluateThis (n : Name) :=
  SuperRef.evaluate plain child.1.prototype Delete.current n.index child.2

theorem first_error (n : Name) :
    evaluateThis n = some (.throwValue (referenceError child.2).1,(referenceError child.2).2) :=
  (SuperRef.uninitialized_get (receiver := Delete.current) (home := child.1.prototype)
    (ops := plain) (index := n.index) (h := child.2) (Delete.uninitialized rfl))

theorem second_error :
    let first := referenceError child.2
    let caught := put first.2 "caught" first.1
    let second := referenceError caught
    finishDerived caught = some (.throwValue second.1,second.2) ∧ second.1 ≠ first.1 ∧
      ObjectBox.lookup second.2 "caught" = some first.1 ∧
      CompoundEnv.referenceMatch second.2 second.1 = true :=
  ⟨rfl,by decide,rfl,rfl⟩

def unbound (n : Name) (expected : Expected) : Option World := do
  let (.throwValue err,t) ← evaluateThis n | none
  let (.throwValue _,w) ← finishDerived (put t "caught" err) | none
  let actual ← ObjectBox.lookup w "caught"
  guard (expected.agrees w actual none)
  return w

def Unbound (n : Name) (expected : Expected) (w : World) :=
  ∃ err t later, evaluateThis n = some (.throwValue err,t) ∧
    finishDerived (put t "caught" err) = some (.throwValue later,w) ∧
    later ≠ err ∧ CompoundEnv.referenceMatch w later = true ∧
    ObjectBox.lookup w "caught" = some err ∧ expected.agrees w err none = true

theorem unbound_iff {n : Name} {expected : Expected} {w : World} :
    unbound n expected = some w ↔ Unbound n expected w := by
  constructor
  · intro ok
    rw [unbound,first_error] at ok
    dsimp only [Bind.bind,Option.bind] at ok
    obtain ⟨second,distinct,stored,ref⟩ := second_error
    rw [second] at ok
    dsimp only at ok
    rw [stored] at ok
    dsimp only at ok
    cases agrees : expected.agrees _ _ none with
    | false => rw [agrees] at ok;cases ok
    | true =>
      rw [agrees] at ok
      cases ok
      exact ⟨_,_,_,first_error n,second,distinct,ref,stored,agrees⟩
  · rintro ⟨err,t,later,inner,outer,_,_,stored,agrees⟩
    rw [unbound,inner]
    dsimp only [Bind.bind,Option.bind]
    rw [outer]
    dsimp only
    rw [stored]
    dsimp only
    rw [agrees];rfl
end JsProof.Test262.SuperErrors
