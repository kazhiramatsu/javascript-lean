import ObjectExoticPrimitive
import ObjectAssignPlan

/-! ECMA-262 §7.2.13, the object on the left and Number on the
right when the default hint produces a Number. Other primitive
results need separate conversion rules and remain unsupported. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.LooseNumber
open Values (Number)
open Conversion (Operations)
open Conversion.Exotic (Converts)

variable {S : Type}

def run (ops : Operations S) (symbol : SymbolId) (h : Heap S) (i : ObjectId)
    (x : Number) : Option (Bool × Heap S) := do
  let (.normal (.primitive (.number n)),t) ← Conversion.Exotic.run ops symbol h none
    (.object i) | none
  return (n.strictEqual x,t)

def Steps (ops : Operations S) (symbol : SymbolId) (h : Heap S) (i : ObjectId)
    (x : Number) (answer : Bool) (t : Heap S) : Prop :=
  ∃ n, Converts ops symbol h none (.object i) (.normal (.primitive (.number n)),t) ∧
    n.strictEqual x = answer

theorem run_iff {ops : Operations S} {symbol h i x b t} :
    run ops symbol h i x = some (b,t) ↔ Steps ops symbol h i x b t := by
  constructor
  · intro h
    obtain ⟨⟨value,u⟩,ok,eq⟩ := Assign.bind_some_iff.mp h
    cases value with
    | normal v =>
      cases v with
      | primitive d =>
        cases d <;> cases eq
        exact ⟨_,Conversion.Exotic.run_iff.mp ok,rfl⟩
      | _ => cases eq
    | _ => cases eq
  · rintro ⟨_,converted,rfl⟩
    rw [run,Conversion.Exotic.run_iff.mpr converted]
    rfl

theorem unique {ops : Operations S} {symbol h i x b t c u}
    (first : Steps ops symbol h i x b t) (second : Steps ops symbol h i x c u) :
    (b,t) = (c,u) :=
  Option.some.inj ((run_iff.mpr first).symm.trans (run_iff.mpr second))

end JsProof.Objects.LooseNumber
