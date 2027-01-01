import JSiteTypedFlags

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
    | sym39 => exact binary r39 fun _ _ _ _ _ _ => boolean _
    | sym1019 => exact binary r1019 fun _ _ _ _ _ _ => boolean _
    | sym48 => exact flagLt
    | sym49 => exact flagLe
    | sym50 => exact flagGt
    | sym51 => exact flagGe
    | Forall_2 => exact flagForall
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
    | Mem_2 => exact binary r68 fun _ _ _ _ _ _ => boolean _
    | ZNth_3 => exact flagZnth
    | abort_1 => exact unary r74 fun _ _ _ => boolean _
    | abrupt_res_1 => exact unary r79 fun _ _ _ => boolean _
    | arguments_first_and_rest_2 => exact binary r84 fun _ _ _ _ _ _ => boolean _
    | arguments_from_2 => exact binary r85 fun _ _ _ _ _ _ => boolean _
    | attributes_change_accessor_on_non_configurable_2 => exact flagAttributesChangeAccessorOnNonConfigurable
    | attributes_change_data_on_non_configurable_2 => exact flagAttributesChangeDataOnNonConfigurable
    | attributes_change_enumerable_on_non_configurable_2 => exact flagAttributesChangeEnumerableOnNonConfigurable
    | attributes_configurable_1 => exact flagAttributesConfigurable
    | attributes_enumerable_1 => exact flagAttributesEnumerable
    | attributes_is_data_1 => exact flagAttributesIsData
    | attributes_writable_1 => exact flagAttributesWritable
    | add_infos_prog_2 => exact markProgram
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
    | attributes_data_writable_1 => exact flagAttributesDataWritable
    | bitwise_op_2 => exact binary r120 fun _ _ _ _ _ _ => boolean _
    | callable_3 => exact triple r142 fun _ _ _ => boolean _
    | convert_value_to_boolean_1 => exact unary r154 fun x _ _ => partialBoolean x
    | decl_env_record_binds_4 => exact four r155 fun _ _ _ _ => boolean _
    | decl_env_record_indom_2 => exact binary r156 fun _ _ _ _ _ _ => boolean _
    | descriptor_contains_2 => exact flagDescriptorContains
    | descriptor_inconsistent_1 => exact flagDescriptorInconsistent
    | descriptor_is_accessor_1 => exact flagDescriptorIsAccessor
    | descriptor_is_data_1 => exact flagDescriptorIsData
    | descriptor_is_generic_1 => exact flagDescriptorIsGeneric
    | descriptor_writable_1 => exact flagDescriptorWritable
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
    | lazy_op_2 => exact binary r304 fun _ _ _ _ _ _ => boolean _
    | mutability_is_mutable_1 => exact unary r312 fun _ _ _ => boolean _
    | neg_1 => exact unary r319 fun _ _ _ => boolean _
    | negb_1 => exact unary r320 fun _ _ _ => boolean _
    | object_binds_3 => exact triple r324 fun _ _ _ => boolean _
    | object_class_3 => exact triple r329 fun _ _ _ => boolean _
    | object_extensible_3 => exact triple r337 fun _ _ _ => boolean _
    | object_heap_set_extensible_4 => exact four r348 fun _ _ _ _ => boolean _
    | object_method_4 => exact four r349 fun _ _ _ _ => boolean _
    | object_prim_value_3 => exact triple r352 fun _ _ _ => boolean _
    | object_proto_3 => exact triple r357 fun _ _ _ => boolean _
    | object_properties_enumerable_keys_as_list_3 => exact triple r354 fun s l x => ownKeysFlag s l x true
    | object_properties_keys_as_list_3 => exact triple r355 fun s l x => ownKeysFlag s l x false
    | object_property_4 => exact flagObjectProperty
    | object_rem_property_4 => exact flagObjectRemProperty
    | object_set_property_5 => exact flagObjectSetProperty
    | lexical_env_alloc_decl_2 => exact allocDecl
    | lexical_env_alloc_object_4 => exact allocEnvObject
    | object_alloc_2 => exact allocObject
    | object_for_args_object_6 => exact objectArgs
    | object_for_array_2 => exact objectSlot r340 "object_define_own_prop_" (fun _ _ => rfl)
    | object_new_2 => exact objectNew
    | object_set_class_2 => exact objectClass
    | object_set_extensible_2 => exact objectFlag r363 (fun _ _ => rfl)
    | object_with_extension_2 => exact objectFlag r368 (fun _ _ => rfl)
    | object_set_proto_2 => exact objectPrototype
    | length_1 => exact unary r305 fun x _ _ => integer x.args.length
    | nil_0 => exact nilRule
    | _ => exact unrelated rfl
  | group5 h =>
    cases h with
    | other_preftypes_1 => exact preferred
    | parse_3 => exact triple r381 fun _ _ _ => boolean _
    | prepost_op_3 => exact triple r435 fun _ _ _ => boolean _
    | prepost_unary_op_1 => exact unary r436 fun _ _ _ => boolean _
    | regular_unary_op_1 => exact unary r466 fun _ _ _ => boolean _
    | prog_intro_strictness_1 => exact flagProgIntroStrictness
    | puremath_op_2 => exact binary r452 fun _ _ _ _ _ _ => boolean _
    | ref_has_primitive_base_1 => exact unary r458 fun _ _ _ => boolean _
    | ref_is_property_1 => exact unary r460 fun _ _ _ => boolean _
    | ref_is_unresolvable_1 => exact unary r461 fun _ _ _ => boolean _
    | ref_strict_1 => exact flagRefStrict
    | ref_is_env_record_2 => exact binary r459 fun _ _ _ _ _ _ => boolean _
    | ref_is_value_2 => exact binary r462 fun _ _ _ _ _ _ => boolean _
    | regular_binary_op_1 => exact unary r465 fun _ _ _ => boolean _
    | res_label_in_2 => exact binary r471 fun _ _ _ _ _ _ => boolean _
    | prog_funcdecl_1 => exact programFunctions
    | object_with_primitive_value_2 => exact objectPrimitive
    | object_with_details_8 => exact objectDetails
    | object_with_get_2 => exact objectSlot r369 "object_get_" (fun _ _ => rfl)
    | object_with_get_own_property_2 => exact objectSlot r370 "object_get_own_prop_" (fun _ _ => rfl)
    | object_with_invokation_4 => exact objectCalls
    | object_write_3 => exact writeObject
    | ref_create_env_loc_3 => exact envRef
    | ref_create_value_3 => exact valueRef
    | res_break_1 => exact breakRes
    | res_continue_1 => exact continueRes
    | res_empty_0 => exact emptyRes
    | res_intro_3 => exact fullRes
    | _ => exact unrelated rfl
  | group6 h =>
    cases h with
    | resvalue_is_ref_1 => exact unary r483 fun _ _ _ => boolean _
    | shift_op_3 => exact triple r487 fun _ _ _ => boolean _
    | spec_function_get_error_case_3 => exact triple r737 fun _ _ _ => boolean _
    | strict_equality_test_2 => exact binary r984 fun _ _ _ _ _ _ => boolean _
    | value_viewable_as_4 => exact four r1017 fun _ _ _ _ => boolean _
    | abort_intercepted_expr_1 => exact unary r75 fun _ _ _ => boolean _
    | abort_intercepted_stat_1 => exact unary r78 fun _ _ _ => boolean _
    | abort_intercepted_prog_1 => exact unary r76 fun _ _ _ => boolean _
    | abort_intercepted_spec_1 => exact unary r77 fun _ _ _ => boolean false
    | state_initial_0 => exact nullary (s:=.t_state) r983 bootFrame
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
  | group3 h =>
    cases h with
    | env_record_binds_3 => exact triple r179 fun _ _ _ => boolean _
    | eqSection_1 => exact flagEqsection
    | equality_test_for_same_type_3 => exact triple r185 fun _ _ _ => boolean _
    | execution_ctx_strict_1 => exact flagExecutionCtxStrict
    | false_0 => exact nullary r286 (boolean false)
    | true_0 => exact nullary r996 (boolean true)
    | strictness_false_0 => exact nullary r985 (boolean false)
    | strictness_true_0 => exact nullary r986 (boolean true)
    | throw_true_0 => exact nullary r995 (boolean true)
    | throw_false_0 => exact nullary r993 (boolean false)
    | throw_irrelevant_0 => exact nullary r994 (boolean false)
    | provide_this_true_0 => exact nullary r451 (boolean true)
    | funcbody_empty_1 => exact unary r289 fun _ _ _ => boolean _
    | funcbody_is_strict_1 => exact flagFuncbodyIsStrict
    | implementation_prealloc_1 => exact unary r296 fun _ _ _ => boolean false
    | inequality_op_3 => exact triple r297 fun _ _ _ => boolean _
    | is_callable_2 => exact binary r300 fun _ _ _ _ _ _ => boolean _
    | is_syntactic_eval_1 => exact unary r301 fun _ _ _ => boolean _
    | funcbody_prog_1 => exact bodyProgram
    | funcdecl_body_1 => exact declarationBody
    | env_record_write_3 => exact writeEnv
    | env_record_write_decl_env_5 => exact writeDeclaration
    | execution_ctx_initial_1 => exact initialContext
    | execution_ctx_intro_same_3 => exact sameContext
    | execution_ctx_with_lex_2 => exact lexical
    | execution_ctx_with_lex_same_2 => exact lexicalBoth
    | _ => exact unrelated rfl
  | group7 h =>
    cases h with
    | object_extensible__1 => exact flagObjectExtensible
    | _ => exact unrelated rfl
  | group9 h => cases h <;> exact unrelated rfl
  | group10 h =>
    cases h with
    | element_stat_1 => exact elementStatement
    | element_func_decl_3 => exact elementFunction
    | env_record_decl_1 => exact decl
    | env_record_object_2 => exact envObject
    | _ => exact unrelated rfl
  | group11 h => cases h <;> exact unrelated rfl
  | group12 h => cases h <;> exact unrelated rfl
  | group13 h =>
    cases h with
    | funcbody_intro_2 => exact buildBody
    | literal_string_1 => exact literalText
    | native_error_range_0 => exact simple (s:=.t_native_error) r315 (fun _ => ⟨"native_error_range",rfl,by decide⟩)
    | native_error_ref_0 => exact simple (s:=.t_native_error) r316 (fun _ => ⟨"native_error_ref",rfl,by decide⟩)
    | native_error_syntax_0 => exact simple (s:=.t_native_error) r317 (fun _ => ⟨"native_error_syntax",rfl,by decide⟩)
    | native_error_type_0 => exact simple (s:=.t_native_error) r318 (fun _ => ⟨"native_error_type",rfl,by decide⟩)
    | prealloc_array_0 => exact preset r382
    | prealloc_array_is_array_0 => exact preset r383
    | prealloc_array_proto_0 => exact preset r384
    | prealloc_array_proto_join_0 => exact preset r385
    | prealloc_array_proto_pop_0 => exact preset r386
    | prealloc_array_proto_push_0 => exact preset r387
    | prealloc_array_proto_to_string_0 => exact preset r388
    | prealloc_bool_0 => exact preset r389
    | prealloc_bool_proto_0 => exact preset r390
    | prealloc_bool_proto_to_string_0 => exact preset r391
    | prealloc_bool_proto_value_of_0 => exact preset r392
    | prealloc_error_0 => exact preset r393
    | prealloc_error_proto_0 => exact preset r394
    | prealloc_error_proto_to_string_0 => exact preset r395
    | prealloc_function_proto_0 => exact preset r396
    | prealloc_function_proto_apply_0 => exact preset r397
    | prealloc_function_proto_bind_0 => exact preset r398
    | _ => exact unrelated rfl
  | group14 h =>
    cases h with
    | prealloc_function_proto_call_0 => exact preset r399
    | prealloc_function_proto_to_string_0 => exact preset r400
    | prealloc_global_0 => exact preset r401
    | prealloc_global_eval_0 => exact preset r402
    | prealloc_global_is_finite_0 => exact preset r403
    | prealloc_global_is_nan_0 => exact preset r404
    | prealloc_native_error_1 => exact errorAddress
    | prealloc_native_error_proto_1 => exact errorProto
    | prealloc_number_0 => exact preset r407
    | prealloc_number_proto_0 => exact preset r408
    | prealloc_number_proto_value_of_0 => exact preset r409
    | prealloc_object_0 => exact preset r410
    | prealloc_object_create_0 => exact preset r411
    | prealloc_object_define_prop_0 => exact preset r412
    | prealloc_object_define_props_0 => exact preset r413
    | prealloc_object_freeze_0 => exact preset r414
    | prealloc_object_get_own_prop_descriptor_0 => exact preset r415
    | prealloc_object_get_proto_of_0 => exact preset r416
    | prealloc_object_is_extensible_0 => exact preset r417
    | prealloc_object_is_frozen_0 => exact preset r418
    | prealloc_object_is_sealed_0 => exact preset r419
    | prealloc_object_prevent_extensions_0 => exact preset r420
    | prealloc_object_proto_0 => exact preset r421
    | prealloc_object_proto_has_own_prop_0 => exact preset r422
    | prealloc_object_proto_is_prototype_of_0 => exact preset r423
    | prealloc_object_proto_prop_is_enumerable_0 => exact preset r424
    | prealloc_object_proto_to_string_0 => exact preset r425
    | prealloc_object_proto_value_of_0 => exact preset r426
    | prealloc_object_seal_0 => exact preset r427
    | prealloc_string_0 => exact preset r428
    | prealloc_string_proto_0 => exact preset r429
    | prealloc_string_proto_to_string_0 => exact preset r430
  | group15 h =>
    cases h with
    | preftype_number_0 => exact simple (s:=.t_preftype) r433 fun _ => .inr rfl
    | preftype_string_0 => exact simple (s:=.t_preftype) r434 fun _ => .inl rfl
    | prog_intro_2 => exact programRule
    | prealloc_string_proto_value_of_0 => exact preset r431
    | prealloc_throw_type_error_0 => exact preset r432
    | _ => exact unrelated rfl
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
  | unbox _ h => exact h.2 _ (List.mem_singleton_self _)
  | member _ pos h => exact h.2 _ pos
    -- The sequence stores its elements even if the full list isn't clean.
  | astBool _ => exact fun _ => .inr rfl
  | astNumber _ _ => exact fun _ => .inr rfl
  | astNull => exact fun _ => .inl rfl
  | decl _ _ _ _ _ body => exact declaration _ _ _ body
  | readObj _ _ found state _ => exact fun _ => Frame.objectAt state found
  | readEnv _ _ found state _ => exact Frame.envAt state found
  | objPart _ row => exact fun _ => fromEnv row
  | objectId i => exact fun _ => ⟨i,rfl⟩
  | builtin _ h => exact h
  | allocated i _ => exact fun _ => ⟨i,rfl⟩
  | native s seen =>
    simp at seen
    rcases seen with rfl|rfl <;> exact fun _ => ⟨_,rfl,by decide⟩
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

theorem boolFits (x : E .t_bool) (ok : x.val.ok = true) : Site.Fits x := by
  obtain ⟨b,eq⟩ := typed x.property ok
  unfold Site.Fits
  rw [eq]
  exact Site.flagRep b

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
