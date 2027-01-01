import JSiteTypedNumbers

/-!
Only typed operations producing a tracked type require a transfer rule.
The catch-all branches are proved by reduction of 'tracked', never by
hypothesizing a return shape. A future operation returning one of those
types will fail to elaborate here until its behavior is proved.
-/
namespace JsProof.JSCert.Typed.Stored
open Concrete Total Objects SiteModel
set_option maxRecDepth 16000
set_option maxHeartbeats 6000000
set_option backward.match.sparseCases false

theorem signatures {k ts s} (sig : Signature k ts s) : Produces k ts s := by
  cases sig with
  | group0 h =>
    cases h with
    | sym36 => exact unary r36 fun _ h _ => h
    | abs_1 => exact absolute
    | JsNumber_modulo_32_1 => exact modulo
    | JsNumber_int32_bitwise_not_1 => exact bitComplement
    | sym40 => exact plus
    | sym43 => exact minus
    | sym44 => exact nullary r44 (integer 0)
    | sym45 => exact nullary r45 (integer 1)
    | sym46 => exact nullary r46 (integer 4294967295)
    | JsNumber_add_0 => exact simple (s:=.t_math) r55 (fun _ => List.Mem.head _)
    | JsNumber_infinity_0 => exact nullary r56 (number .posInfinity)
    | JsNumber_nan_0 => exact nullary r59 (number .nan)
    | JsNumber_neg_infinity_0 => exact nullary r61 (number .negInfinity)
    | JsNumber_zero_0 => exact nullary r66 (number .posZero)
    | JsNumber_neg_1 => exact negate
    | convert_number_to_integer_1 => exact toInteger
    | JsNumber_of_int_1 => exact fromInteger
    | JsNumber_to_int32_1 => exact int32
    | JsNumber_to_uint32_1 => exact uint32
    | sym38 => exact snocRule
    | sym41 => exact appendRule r41 (fun _ _ => rfl)
    | LibList_append_2 => exact appendRule r67 (fun _ _ => rfl)
    | sym42 => exact pairRule
    | _ => exact unrelated rfl
  | group1 h =>
    cases h with
    | String_length_1 => exact textLength
    | None_0 => exact noneRule
    | Some_1 => exact someRule
    | attributes_accessor_intro_4 => exact accessor
    | attributes_accessor_of_attributes_data_1 => exact swapAccessor
    | attributes_accessor_of_descriptor_1 => exact accessorFromDescriptor
    | attributes_data_intro_4 => exact data
    | attributes_data_intro_all_true_1 => exact fresh
    | attributes_data_intro_constant_1 => exact constant
    | attributes_data_of_attributes_accessor_1 => exact swapData
    | attributes_data_of_descriptor_1 => exact dataFromDescriptor
    | attributes_data_with_value_2 => exact changeData
    | attributes_data_with_writable_2 => exact changeWrite
    | _ => exact unrelated rfl
  | group2 h =>
    cases h with
    | convert_prim_to_number_1 => exact primNumber
    | descriptor_intro_6 => exact beginFields
    | descriptor_intro_empty_0 => exact blankFields
    | descriptor_of_attributes_1 => exact fullFields
    | descriptor_intro_data_4 => exact dataFields
    | descriptor_with_configurable_2 => exact changeConfigurable
    | descriptor_with_enumerable_2 => exact changeEnumerable
    | descriptor_with_get_2 => exact changeGetter
    | descriptor_with_set_2 => exact changeSetter
    | descriptor_with_value_2 => exact changeValue
    | descriptor_with_writable_2 => exact changeWritable
    | attributes_update_2 => exact update
    | attributes_with_configurable_2 => exact changeConfig
    | _ => exact unrelated rfl
  | group4 h =>
    cases h with
    | length_1 => exact unary r305 fun x _ _ => integer x.args.length
    | nil_0 => exact nilRule
    | _ => exact unrelated rfl
  | group5 h =>
    cases h with
    | ref_create_env_loc_3 => exact envRef
    | ref_create_value_3 => exact valueRef
    | res_break_1 => exact breakRes
    | res_continue_1 => exact continueRes
    | res_empty_0 => exact emptyRes
    | res_intro_3 => exact fullRes
    | _ => exact unrelated rfl
  | group6 h =>
    cases h with
    | res_normal_1 => exact normalRes
    | res_overwrite_value_if_empty_2 => exact overwriteRes
    | res_return_1 => exact returnRes
    | res_throw_1 => exact throwRes
    | unsome_default_2 => exact unboxRule
    | sym47 => exact consRule
    | _ => exact unrelated rfl
  | group8 h =>
    cases h with
    | attributes_accessor_of_1 => exact eraseAccessor
    | attributes_data_of_1 => exact eraseData
    | _ => exact unrelated rfl
  | group3 h => cases h <;> exact unrelated rfl
  | group7 h => cases h <;> exact unrelated rfl
  | group9 h => cases h <;> exact unrelated rfl
  | group10 h => cases h <;> exact unrelated rfl
  | group11 h => cases h <;> exact unrelated rfl
  | group12 h => cases h <;> exact unrelated rfl
  | group13 h => cases h <;> exact unrelated rfl
  | group14 h => cases h <;> exact unrelated rfl
  | group15 h => cases h <;> exact unrelated rfl
  | group16 h => cases h <;> exact unrelated rfl
  | group17 h => cases h <;> exact unrelated rfl
  | group18 h => cases h <;> exact unrelated rfl
  | group19 h => cases h <;> exact unrelated rfl
  | group20 h => cases h <;> exact unrelated rfl
  | group21 h => cases h <;> exact unrelated rfl
  | group22 h => cases h <;> exact unrelated rfl
  | group23 h => cases h <;> exact unrelated rfl
  | group24 h => cases h <;> exact unrelated rfl
  | group25 h => cases h <;> exact unrelated rfl
  | group26 h => cases h <;> exact unrelated rfl
  | group27 h =>
    cases h with
    | spec_to_boolean_0 => exact simple (s:=.t_conv) r863 (fun _ => ⟨"spec_to_boolean",rfl,by decide⟩)
    | _ => exact unrelated rfl
  | group28 h =>
    cases h with
    | spec_to_number_0 => exact simple (s:=.t_conv) r890 (fun _ => ⟨"spec_to_number",rfl,by decide⟩)
    | spec_to_object_0 => exact simple (s:=.t_conv) r893 (fun _ => ⟨"spec_to_object",rfl,by decide⟩)
    | spec_to_primitive_auto_0 => exact simple (s:=.t_conv) r896 (fun _ => ⟨"spec_to_primitive_auto",rfl,by decide⟩)
    | spec_to_int32_0 => exact simple (s:=.t_specfn) r885 (fun _ => ⟨"spec_to_int32",rfl,by decide⟩)
    | spec_to_uint32_0 => exact simple (s:=.t_specfn) r900 (fun _ => ⟨"spec_to_uint32",rfl,by decide⟩)
    | _ => exact unrelated rfl
  | group29 h => cases h <;> exact unrelated rfl
  | group30 h => cases h <;> exact unrelated rfl
  | group31 h =>
    cases h with
    | apply_2 => exact applyUnary
    | apply_3 => exact applyNumbers
    | alt2 => exact applyInts
    | _ => exact unrelated rfl

theorem typed {a x} (h : Has a x) : Stable a x := by
  induction h using Has.rec (motive_2 := fun ts xs _ => Many ts xs) with
  | apply sig _ h => exact signatures sig h
  | first _ h => exact (h _ _ rfl).1
  | second _ h => exact (h _ _ rfl).2
  | unbox _ h => exact h _ (List.mem_singleton_self _)
  | member _ pos h => exact h.2 _ pos
    -- The sequence stores its elements even if the full list isn't clean.
  | own _ _ _ => exact makeAttr _
  | fields f => exact field f
  | integer i => exact integer i
  | number n => exact number n
  | unary b => cases b <;> exact fun _ => ⟨_,rfl,by decide⟩
  | math _ member => exact fun _ => List.Mem.tail _ member
  | bits _ member => exact fun _ => member
  | data v w e c => exact makeData v w e c
  | accessor g s e c => exact makeAccessor g s e c
  | nil => exact .nil
  | cons _ _ x t => exact .cons x t
  | _ => exact True.intro

theorem integerFits (x : E .t_int) (ok : x.val.ok = true) : Site.Fits x := by
  obtain ⟨i,eq⟩ := typed x.property ok
  unfold Site.Fits
  rw [eq]
  exact .int i

theorem numberFits (x : E .t_number) (ok : x.val.ok = true) : Site.Fits x := by
  obtain ⟨n,eq⟩ := typed x.property ok
  unfold Site.Fits
  rw [eq]
  exact Site.numberRep n

theorem refFits (x : E .t_ref) (ok : x.val.ok = true) : Site.Fits x := by
  obtain ⟨a,b,c,e⟩ := typed x.property ok
  unfold Site.Fits
  rw [e] at ok ⊢
  apply rep_iff.mpr
  refine ⟨ok,⟨rfl,rfl⟩,?_⟩
  have tag : route "ref" 3 ≠ some ("ref",3,"node") := by decide +kernel
  intro _ _ edge
  cases edge with
  | operand _ _ hit => exact False.elim (tag hit)

theorem resFits (x : E .t_res) (ok : x.val.ok = true) : Site.Fits x := by
  obtain ⟨a,b,c,e⟩ := typed x.property ok
  unfold Site.Fits
  rw [e] at ok ⊢
  apply rep_iff.mpr
  refine ⟨ok,⟨rfl,rfl⟩,?_⟩
  have tag : route "res" 3 ≠ some ("res",3,"node") := by decide +kernel
  intro _ _ edge
  cases edge with
  | operand _ _ hit => exact False.elim (tag hit)

theorem fieldsFits (x : E .t_descriptor) (ok : x.val.ok = true) : Site.Fits x := by
  obtain ⟨f,e⟩ := typed x.property ok
  unfold Site.Fits
  rw [e]
  exact Site.descriptorRep f

theorem attrFits (x : E .t_attributes) (ok : x.val.ok = true) : Site.Fits x := by
  obtain ⟨a,e⟩ := typed x.property ok
  unfold Site.Fits
  rw [e]
  exact .attr _

theorem dataFits (x : E .t_attributes_data) (ok : x.val.ok = true) : Site.Fits x := by
  obtain ⟨v,w,e,c,eq⟩ := typed x.property ok
  unfold Site.Fits
  rw [eq]
  exact Site.dataRep v w e c

theorem accessorFits (x : E .t_attributes_accessor) (ok : x.val.ok = true) : Site.Fits x := by
  obtain ⟨g,s,e,c,eq⟩ := typed x.property ok
  unfold Site.Fits
  rw [eq]
  exact Site.accessorRep g s e c

end JsProof.JSCert.Typed.Stored

namespace JsProof.JSCert.Typed.Stored
open Concrete Total

/-- Cleanliness is essential, even for a tracked sort. This raw value
exists by applying the well-typed but invalid Boolean accessor operation.
This counterexample alone does not show reachability of a rule. -/
theorem trackedFault :
    ∃ x : E .t_attributes_accessor, Stable .t_attributes_accessor x.val ∧
      x.val = .fault "attributes_accessor_intro" ∧ ¬ Site.Fits x := by
  obtain ⟨v,b,_,_,err⟩ := invalidAccessor
  let x := F.attributes_accessor_intro_4 v v b b
  refine ⟨x,typed x.property,err,fun rep => ?_⟩
  have ok : (F.attributes_accessor_intro_4 v v b b).val.ok = true := SiteModel.Rep.clean rep
  rw [err] at ok
  simp [T.ok] at ok

end JsProof.JSCert.Typed.Stored
