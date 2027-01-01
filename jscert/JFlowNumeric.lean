import FlowSpecs
import Test262NumberSurfaceRealm

/-!
The source constants use the numeric values checked by the pinned
descriptor and arithmetic models. Distinguish the exact rounding of
the specified decimal approximations from a theorem about real-valued
transcendental functions.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.FlowBridge.Numeric
open Flow Test262
variable {sys : Machine} {s : World} {m : Module}

theorem table (k : NumberSurface.Constant) :
    let tag := Fixed.numeric (.checked k)
    tag.property = k.key ∧
      Module.fixedValue m tag = number k.value ∧
      Fixed.read tag.base k.key = some tag ∧
      NumberSurface.Inspected k := by
  intro tag
  have same : tag.property = k.key := by cases k <;> rfl
  exact ⟨same,rfl,same ▸ tag.recognized,NumberSurface.inspected k⟩

theorem constant (k : NumberSurface.Constant)
    (absent : Module.reference m s (NumericProperty.checked k).base = none) :
    Runs sys (eval m (.fixed (.numeric (.checked k)))) s (.ok (number k.value)) s ∧
      IntrinsicOwn.Reads NumberSurface.world k.holder k.key (number k.value) ∧
      PrototypeGuards.Refuses NumberSurface.world k.holder k.key :=
  ⟨Runs.fixed_value absent,NumberSurface.readable k,(NumberSurface.inspected k).2⟩

theorem math (p : NumericProperty) (whereMath : p.base = "Math") :
    ∃ c, Constants.math p.label = some c ∧ p.value = c.value := by
  cases p with
  | checked k =>
    cases k with
    | sqrtHalf => exact ⟨.sqrtHalf,rfl,rfl⟩
    | _ => exact absurd whereMath (by decide +kernel)
  | _ => exact ⟨_,rfl,rfl⟩

theorem rounded (p : NumericProperty) (whereMath : p.base = "Math")
    (absent : Module.reference m s "Math" = none) :
    ∃ c, Constants.math p.label = some c ∧
      Decimal.Rounded false c.rational.1 c.rational.2 p.value ∧
      Runs sys (eval m (.fixed (.numeric p))) s (.ok (number p.value)) s := by
  obtain ⟨c,hit,value⟩ := math p whereMath
  refine ⟨c,hit,?_,Runs.fixed_value (p := .numeric p) ?_⟩
  · rw [value]; exact c.rounded
  · change Module.reference m s p.base = none
    rw [whereMath]
    exact absent

end JsProof.JSCert.FlowBridge.Numeric
