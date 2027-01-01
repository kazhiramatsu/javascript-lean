import JSourceNamedState

/-! A concrete way to obtain a live global alias for any valid value.
    The empty global slot and its prototype are checked before applying
    ordinary DefineOwnProperty. The configurable bit remains explicit. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
set_option Elab.async false
set_option autoImplicit false

namespace JsProof.JSCert.Source
open Concrete Typed Values
open Typed.Total Typed.Total.Heap Typed.Invariant Typed.Invariant.Window
open JsProof.Test262

attribute [local irreducible] JsProof.JSCert.Concrete.op

open Typed.Invariant.Control Script
variable {cfg : Input} {st post : E .t_state} {mode w e c : Bool}
  {name word : Text} {v : Objects.Value} {i : Nat}

open Objects.Properties (Fields)

theorem Named.data (v : Objects.Value) (configurable : Bool) :
    let d := Objects.Descriptor.data v true true configurable
    let f := HeapReplay.fields d
    HeapReplay.attribute d =
      choose (α := E .t_attributes)
        (holds (F.descriptor_is_generic_1 f) ∨ holds (F.descriptor_is_data_1 f))
        (F.attributes_data_of_descriptor_1 f) (F.attributes_accessor_of_descriptor_1 f) := by
  intro d f
  have known : holds (F.descriptor_is_data_1 f) := by
    change op {} "descriptor_is_data" [.fields (Fields.full d)] = yes
    simp only [op,T.ok,List.all_cons,List.all_nil]
    rfl
  rw [choose,ite_eq_left (.inr known)]
  apply Subtype.ext
  have convert : (F.attributes_data_of_descriptor_1 f).val = .attr d := by
    change op {} "attributes_data_of_descriptor" [.fields (Fields.full d)] = _
    simp only [op,T.ok,List.all_cons,List.all_nil]
    rfl
  change _ = op {} "attributes_data_of" [(F.attributes_data_of_descriptor_1 f).val]
  rw [convert]
  exact (compute_eq (xs:=[.attr d]) r100 (single_ok (by simp [T.ok])) rfl).symm

def Named.install (st post : E .t_state) (valid : Text.Valid name)
    (v : Objects.Value) (configurable : Bool) : Prop :=
  ∀ cfg : Input, ∀ cx : E .t_execution_ctx, Execution.Derives cfg
    (.expr st cx (F.spec_object_define_own_prop_4 Property.root (HeapReplay.key valid)
      (HeapReplay.fields (.data v true true configurable)) F.throw_true_0)
      (F.out_ter_2 post F.true_0))

theorem Named.establish (table : Property.Table st) (valid : Text.Representable name)
    (allowed : Property.admits name = true)
    (missing : Property.readOwn st.val Property.root.val (.string name) = none)
    (value : Typed.Invariant.Value st.val (.val v)) (configurable : Bool) :
    ∃ post, Named post name v true true configurable ∧
      Property.Frame st post Property.root name ∧ Named.install st post valid.1 v configurable := by
  obtain ⟨other,_,proto⟩ := Property.admitted.mp allowed
  obtain ⟨obj,tag,m,heap,methods,openObj⟩ := table.heap
  let desc := Objects.Descriptor.data v true true configurable
  let post := heap.put valid.1 desc
  have step : Property.Frame st post Property.root name :=
    Property.Frame.data heap valid.1 table.state value
  refine ⟨post,⟨table.after step other,valid,value.later step.later,?_⟩,step,?_⟩
  · rw [Property.readOwn,(heap.afterPut valid.1 desc).found]
    exact obj.own_put _ _
  · intro cfg cx
    have vacant := (table.missing proto missing).here
    have probe := Global.own_exists (key:=HeapReplay.key valid.1) cfg cx table.state vacant rfl
    have check : holds (F.object_method_4 F.object_define_own_prop__0 st Property.root
        F.builtin_define_own_prop_default_0) :=
      heap.method (node_eq (xs:=[]) r335 rfl) (node_eq (xs:=[]) r125 rfl) methods.define
    exact Execution.Derives.red_spec_object_define_own_prop st cx _ _ _ _ _ _ check
      (.red_spec_object_define_own_prop_1_default st cx _ _ _ _ _ _ probe
        (.red_spec_object_define_own_prop_2 st st cx _ _ _ _ F.full_descriptor_undef_0 _ _
          (heap.extensible openObj) (.red_spec_object_define_own_prop_3_undef_true st cx _ _ _ _
            (HeapReplay.attribute desc) post (Named.data v configurable)
            ((heap.set_iff valid.1 desc post).mpr rfl))))

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Named.data
#print axioms JsProof.JSCert.Source.Named.establish
