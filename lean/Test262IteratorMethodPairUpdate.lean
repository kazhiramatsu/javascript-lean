import Test262IteratorMethodChain
import ObjectUpdate

/-! Specialize the §13.4 update rule to a writable numeric public
field. The old value is observed after the write has succeeded.
No object conversion is required, independent of the surrounding
realm's ToPrimitive operations. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.IteratorMethodPair
open Objects Values
open IteratorTrace (Cell Memory)
open IteratorPlan (staticRead static_get)
open IteratorResult (valueKey)
open Compound.ArithmeticNumber (sum)
open GeneratorMeta (V)

def step (h : Memory) (i : ObjectId) : Option (Number × Memory) := do
  let .primitive (.number x) ← staticRead h i valueKey | none
  let y ← sum x (.ofNat 1)
  let (.normal true,t) ← Objects.set IteratorTrace.call h i valueKey (.primitive (.number y))
    (.object i) h.nodes.length | none
  return (x,t)

def numeric (ops : Conversion.Operations Cell) : Compound.Arithmetic Cell :=
  ⟨ops,Symbols.Constant.toPrimitive.id,fun v =>
      match v with
      | .primitive (.number _) => some (.normal v)
      | _ => none,
   fun _ _ _ => none⟩

def actions (i : ObjectId) (ops : Conversion.Operations Cell) :
    Update.Actions Cell ObjectId ObjectId where
  resolve h := some (.normal i,h)
  read h j := do
    let v ← staticRead h j valueKey
    return (.normal (j,v),h)
  arithmetic := numeric ops
  sum := sum
  write h j v := (Objects.set IteratorTrace.call h j valueKey v (.object j)
    h.nodes.length).map (Compound.setResult true)

def Incremented (h : Memory) (i : ObjectId) (x : Number) (t : Memory) :=
  Get IteratorTrace.call h i valueKey (.object i) h.nodes.length (.normal (.primitive (.number x)),h) ∧
  ∃ y, sum x (.ofNat 1) = some y ∧
    Objects.Set IteratorTrace.call h i valueKey (.primitive (.number y))
      (.object i) h.nodes.length (.normal true,t) ∧
    ∀ ops, Update.Executes (actions i ops) ⟨.inc,.after⟩ h (.normal (.primitive (.number x)),t)

theorem incremented {h i x t} (ok : step h i = some (x,t)) : Incremented h i x t := by
  obtain ⟨_,read,rest⟩ := Assign.bind_some_iff.mp ok
  split at rest
  next =>
    obtain ⟨y,added,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨_,set,rest⟩ := Assign.bind_some_iff.mp rest
    split at rest
    next =>
      cases rest
      refine ⟨static_get read _,y,added,set_iff.mpr set,?_⟩
      intro ops
      refine Update.normal_iff.mpr ⟨i,h,i,.primitive (.number x),h,.primitive (.number x),h,
        .primitive (.number y),rfl,?_,Compound.convert_iff.mp rfl,?_,?_,rfl⟩
      · dsimp only [actions]
        rw [read]
        rfl
      · change (do return Objects.Value.primitive (.number (← sum x (.ofNat 1)))) = _
        rw [added]
        rfl
      · dsimp only [actions]
        rw [set]
        rfl
    · cases rest
  · cases rest

end JsProof.Test262.IteratorMethodPair
