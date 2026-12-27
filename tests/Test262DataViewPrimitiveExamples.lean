import Test262DataViewPrimitive

/-! Check the actual lookup order and receiver and hint arguments.
The local machine records events in reverse chronological order. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.DataViewPrimitive.Examples
open Objects Conversion

def summary (p : Hooks) : Option (Objects.Completion Objects.Value × Log) := do
  let (c,h) ← convert p
  return (c,h.extra.reverse)

theorem hint_arguments : Exotic.argument none = TypedArrayBrands.string "default" ∧
    Exotic.argument (some .number) = TypedArrayBrands.string "number" ∧
    Exotic.argument (some .string) = TypedArrayBrands.string "string" := ⟨rfl,rfl,rfl⟩

theorem precedence : summary ⟨some (.method (.number 2)),some .poison,some .poison⟩ =
    some (.normal (.primitive (.number (.ofNat 2))),
      [.get (.symbol symbol),.invoke 2 (.object 0) [TypedArrayBrands.string "number"]]) := by rfl

theorem own_ordinary : summary ⟨some .null,some (.method (.number 1)),some .poison⟩ =
    some (.normal (.primitive (.number (.ofNat 1))),
      [.get (.symbol symbol),.get valueOfKey,.invoke 3 (.object 0) []]) := by rfl

theorem inherited_ordinary : summary ⟨none,none,some (.method (.number 1))⟩ =
    some (.normal (.primitive (.number (.ofNat 1))),
      [.get (.symbol symbol),.get valueOfKey,.invoke 5 (.object 0) [],
       .get toStringKey,.invoke 4 (.object 0) []]) := by rfl

theorem skip_object : summary ⟨none,some (.method (.wrapped 1)),some (.method (.number 2))⟩ =
    some (.normal (.primitive (.number (.ofNat 2))),
      [.get (.symbol symbol),.get valueOfKey,.invoke 3 (.object 0) [],
       .get toStringKey,.invoke 4 (.object 0) []]) := by rfl

theorem exotic_no_fallback : summary ⟨some (.method .object),some .poison,none⟩ =
    some (.typeError,
      [.get (.symbol symbol),.invoke 2 (.object 0) [TypedArrayBrands.string "number"]]) := by rfl

theorem invalid_no_call : summary ⟨some .inert,some .poison,none⟩ =
    some (.typeError,[.get (.symbol symbol)]) := by rfl

theorem no_methods : summary ⟨some .undef,some .null,some .inert⟩ =
    some (.typeError,[.get (.symbol symbol),.get valueOfKey,.get toStringKey]) := by rfl

end JsProof.Test262.DataViewPrimitive.Examples



namespace JsProof.Test262.DataViewPrimitive.Examples
#print axioms JsProof.Test262.DataViewPrimitive.Examples.hint_arguments
#print axioms JsProof.Test262.DataViewPrimitive.Examples.precedence
#print axioms JsProof.Test262.DataViewPrimitive.Examples.own_ordinary
#print axioms JsProof.Test262.DataViewPrimitive.Examples.inherited_ordinary
#print axioms JsProof.Test262.DataViewPrimitive.Examples.skip_object
#print axioms JsProof.Test262.DataViewPrimitive.Examples.exotic_no_fallback
#print axioms JsProof.Test262.DataViewPrimitive.Examples.invalid_no_call
#print axioms JsProof.Test262.DataViewPrimitive.Examples.no_methods
end JsProof.Test262.DataViewPrimitive.Examples
