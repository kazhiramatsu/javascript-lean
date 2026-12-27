import ObjectDataViewRules

/-! Boundary and ordering examples, independent of source selection.
Each conversion updates the observation state. -/
set_option backward.match.sparseCases false

namespace JsProof.Objects.DataViews.Examples

private def fixedSlot : Slot := ⟨1,3,some 8⟩
private def live : Slots := fun i => if i = 0 then some fixedSlot else none
private def view := Value.object 0
private def get64 : Operation := ⟨false,.float64⟩
private def set64 : Operation := ⟨true,.bigInt64⟩
private def get16 : Operation := ⟨false,.uint16⟩
private def set16 : Operation := ⟨true,.int16⟩

private def conversion (idx : Except Error Nat) (removed : Bool) : Conversions Nat :=
  { index := fun state => (idx,state+1)
    value := fun big state => if big then (.error .typeError,state+1) else (.ok .undef,state+1)
    little := true
    observe := fun state _ => if removed && state ≠ 0 then .detached else .live 11 }

theorem brand_first :
    prepare live (.symbol 2) set64 (conversion (.error .rangeError) true) 0 =
      (.error .brand,0) := rfl

theorem index_before_value :
    prepare live view set64 (conversion (.error .rangeError) true) 0 =
      (.error (.index .rangeError),1) := rfl

theorem value_before_detached :
    prepare live view set64 (conversion (.ok 8) true) 0 =
      (.error (.value .typeError),2) := rfl

theorem conversion_before_capacity :
    prepare live view set16 (conversion (.ok 17) true) 0 =
      (.error .bounds,2) := rfl

theorem getter_skips_value :
    prepare live view get16 (conversion (.ok 17) true) 0 =
      (.error .bounds,1) := rfl

theorem one_past :
    prepare live view get16 (conversion (.ok 7) false) 0 =
      (.error .range,1) := rfl

theorem unaligned_last :
    prepare live view get16 (conversion (.ok 6) false) 0 =
      (.ok ⟨get16,1,9,true,none⟩,1) := rfl

theorem store_last :
    prepare live view set16 (conversion (.ok 6) false) 0 =
      (.ok ⟨set16,1,9,true,some .undef⟩,2) := rfl

theorem eight_bytes :
    prepare live view get64 (conversion (.ok 0) false) 0 =
      (.ok ⟨get64,1,3,true,none⟩,1) := rfl

theorem fixed_shrunk :
    locate fixedSlot 0 (.live 10) get16 0 = .error .bounds := rfl

theorem tracking_shrunk :
    locate ⟨1,3,none⟩ 0 (.live 10) get16 0 = .ok 3 := rfl

theorem empty_at_end :
    locate ⟨1,10,none⟩ 0 (.live 10) get16 0 = .error .range := rfl

theorem detached_empty :
    locate ⟨1,0,some 0⟩ 0 .detached get16 0 = .error .bounds := rfl

theorem detached_accessors :
    get live (fun _ => .detached) view .buffer = .ok (.object 1) ∧
    get live (fun _ => .detached) view .byteLength = .error .bounds ∧
    get live (fun _ => .detached) view .byteOffset = .error .bounds :=
  getter_detached (v := fixedSlot) (obj := 0) rfl rfl

end JsProof.Objects.DataViews.Examples




namespace JsProof.Objects.DataViews.Examples
#print axioms JsProof.Objects.DataViews.Examples.brand_first
#print axioms JsProof.Objects.DataViews.Examples.index_before_value
#print axioms JsProof.Objects.DataViews.Examples.value_before_detached
#print axioms JsProof.Objects.DataViews.Examples.conversion_before_capacity
#print axioms JsProof.Objects.DataViews.Examples.getter_skips_value
#print axioms JsProof.Objects.DataViews.Examples.one_past
#print axioms JsProof.Objects.DataViews.Examples.unaligned_last
#print axioms JsProof.Objects.DataViews.Examples.store_last
#print axioms JsProof.Objects.DataViews.Examples.eight_bytes
#print axioms JsProof.Objects.DataViews.Examples.fixed_shrunk
#print axioms JsProof.Objects.DataViews.Examples.tracking_shrunk
#print axioms JsProof.Objects.DataViews.Examples.empty_at_end
#print axioms JsProof.Objects.DataViews.Examples.detached_empty
#print axioms JsProof.Objects.DataViews.Examples.detached_accessors
end JsProof.Objects.DataViews.Examples
