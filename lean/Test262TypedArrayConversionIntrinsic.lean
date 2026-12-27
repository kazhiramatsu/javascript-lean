import Test262TypedArrayConversionField
import Test262TypedArrayLinks
import ObjectDescriptor

/-! Resolve typed-array methods with the actual receiver. The standard
map species path uses the prototype's own constructor and the inherited
%TypedArray%[@@species] accessor. Integer-indexed definition admits a
present value and no forbidden descriptor attributes. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.TypedArrayConversion
open Objects TypedArrays TypedArrayFamily TypedArrayBrands

def Method (d : Device) (name : String) : Prop :=
  let kind := element d.field
  let h := projection kind .prototype (.named name)
  let key := TypedArrayProperties.propertyKey (.named name)
  ∃ e, resolve .prototype name = some e ∧ d.after.callable (.object e.id) = true ∧
    ∀ fallback : Calls Unit, Get fallback h (address .prototype kind) key
      (.object d.array.id) 2 (.normal (.object e.id),h)

theorem method (d : Device) {name : String} {e : Entry}
    (found : resolve .prototype name = some e) : Method d name := by
  obtain ⟨missing,present⟩ := TypedArrayStates.method_link found
  exact ⟨e,found,(method_flags d.after found).1,
    fun _ => ⟨_,inherited missing present _,.data⟩⟩

theorem methods (d : Device) : Method d "fill" ∧ Method d "map" ∧ Method d "set" :=
  ⟨method d (e := ⟨7,.prototype,"fill",1,.validate⟩) rfl,
   method d (e := ⟨19,.prototype,"map",1,.validate⟩) rfl,
   method d (e := ⟨23,.prototype,"set",1,.slot⟩) rfl⟩

def Species (d : Device) : Prop :=
  let kind := element d.field
  let ctor := address .constructor kind
  let proto := projection kind .prototype (.named "constructor")
  let inheritedGetter := projection kind .constructor .species
  ∀ fallback : Calls Unit,
    Get fallback proto (address .prototype kind)
      (TypedArrayProperties.propertyKey (.named "constructor"))
      (.object d.array.id) 1 (.normal (.object ctor),proto) ∧
    Get (TypedArrayInstances.dispatch d.after fallback) inheritedGetter ctor
      (TypedArrayProperties.propertyKey .species) (.object ctor) 2
      (.normal (.object ctor),inheritedGetter)

theorem species (d : Device) : Species d := by
  intro fallback
  let kind := element d.field
  let ctor := address .constructor kind
  let parent := projection kind .constructor .species
  constructor
  · refine ⟨_,.own (holder_node _ _ _) ?_,.data (w := true) (e := false) (c := true)⟩
    rw [own_key];rfl
  · let entry : Entry := ⟨2,.species,"[Symbol.species]",0,.identity⟩
    have found : resolve .species "[Symbol.species]" = some entry := rfl
    have installed : shared .constructor .species =
        some (.accessor (some entry.id) none false true) := rfl
    have reply : TypedArrayInstances.dispatch d.after fallback entry.id (.object ctor) [] parent =
        (.normal (.object ctor),parent) := by
      rw [TypedArrayInstances.dispatch,TypedArrayBrands.call,(method_flags d.after found).1]
      dsimp only [Bool.not_true,Bool.false_eq_true,ite_false,Bind.bind,Option.bind]
      rw [method_node d.after found];rfl
    exact ⟨_,inherited rfl installed kind,reply ▸ Read.getter⟩

def accepts (d : Objects.Properties.Fields) : Bool :=
  d.valid && !d.accessor && d.configurable.getD true &&
    d.enumerable.getD true && d.writable.getD true

theorem value_descriptor (x : Objects.Value) :
    accepts {value := some x} = true ∧
    accepts {value := some x,configurable := some false} = false ∧
    accepts {value := some x,writable := some false} = false ∧
    accepts {value := some x,enumerable := some false} = false := ⟨rfl,rfl,rfl,rfl⟩

end JsProof.Test262.TypedArrayConversion
