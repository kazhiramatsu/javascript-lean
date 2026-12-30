import ObjectIntlLocaleSlotResult

/-!
Locale inputs in an array literal. The three constructed instances have
distinct slot identities, independently of whether their tags coincide.
Literal strings and branded receivers share the final duplicate filter.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.LocaleSlot
open Values (Text)
open Locales (text)
open Canonical (Tags)
open ConstructorRealm (instanceObject)

structure Batch where
  first : Text
  second : Text
  third : Text
  fourth : Text
  calendar : Text
  fifth : Text
  sixth : Text
  deriving DecidableEq, Repr, Lean.ToExpr

def Batch.vals (b : Batch) :=
  [text b.first,.object 6,text b.third,.object 8,text b.fifth,.object 9]

def Batch.initial (b : Batch) := (finalHeap (.calendar b.calendar)).allocate (instanceObject 2)
def Batch.arrays (b : Batch) := (b.initial.2.allocate {prototype:=some 0}).2
def Batch.start (b : Batch) := (b.arrays.allocate (ArrayCallback.Dense.buffer (some 10) b.vals)).2

def mixed (x y z : Slot) : Registry := fun i =>
  if i = 6 then some x.tag else if i = 8 then some y.tag else if i = 9 then some z.tag else none

def evaluate (b : Batch) (result : Tags) : Option Bool := do
  let x ← construct b.second .unchanged
  let y ← construct b.fourth (.calendar b.calendar)
  let z ← construct b.sixth .unchanged
  return checked (mixed x y z) b.vals result

structure Machines (b : Batch) (result : Tags) (x y z : Slot) : Prop where
  first : Created b.second .unchanged x
  second : Created b.fourth (.calendar b.calendar) y
  third : Created b.sixth .unchanged z
  old : Subclass.Uses .locale TagOrder.base 3 2 [text b.second]
  current : Direct (text b.fourth) (.calendar b.calendar) y
  last : Subclass.Uses .locale (finalHeap (.calendar b.calendar)) 3 2 [text b.sixth]
  array : Output (mixed x y z) b.vals result
  outcome : ∀ call ops, invoke (mixed x y z) call ops b.start 10 11 =
    some (Canonical.normal 10 b.start result)

theorem machines {b ys} (ok : evaluate b ys = some true) : ∃ x y z, Machines b ys x y z := by
  obtain ⟨x,first,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨y,second,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨z,third,test⟩ := Assign.bind_some_iff.mp rest
  have result := output (Option.some.inj test)
  exact ⟨x,y,z,created first,created second,created third,(TagOrder.label b.second x.tag).allocate,
    direct _ _ _,Subclass.uses _ _ ⟨_,.own (o:=Subclass.ctor) rfl (Object.own_put _ _ _),.data⟩,
    result,fun call ops => result.array _ _ _ call ops rfl rfl⟩

end JsProof.Objects.Intl.LocaleSlot
