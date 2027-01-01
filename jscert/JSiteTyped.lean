import JSiteTypedFlags
import JSiteTypedValues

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

theorem signatures0 {k ts s} (h : Sign0 k ts s) : Produces k ts s := by
  cases h with
  | sym37 => exact unary r37 fun _ h _ => h
  | JsNumber_to_string_1 => exact formattedString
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
  | JsNumber_add_0 => exact simple (s:=.t_math) r55 (fun _ => ⟨List.Mem.head _,rfl⟩)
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

theorem signatures1 {k ts s} (h : Sign1 k ts s) : Produces k ts s := by
  cases h with
  | String_append_2 => exact joinedString r71 (fun _ _ => rfl)
  | string_concat_2 => exact joinedString r987 (fun _ _ => rfl)
  | attributes_accessor_get_1 => exact getter
  | attributes_accessor_set_1 => exact setter
  | attributes_data_value_1 => exact dataValue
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

theorem signatures2 {k ts s} (h : Sign2 k ts s) : Produces k ts s := by
  cases h with
  | env_loc_global_env_record_0 => intro _ _; trivial
  | convert_bool_to_string_1 => exact truthString
  | convert_literal_to_prim_1 => exact fromLiteral
  | convert_prim_to_string_1 => exact coercedString
  | descriptor_value_1 => exact descriptorValue
  | attributes_data_writable_1 => exact flagAttributesDataWritable
  | bitwise_op_2 => exact binary r120 fun _ _ _ _ _ _ => boolean _
  | callable_3 => exact triple r142 fun _ _ _ => boolean _
  | convert_value_to_boolean_1 => exact partialBoolean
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

theorem signatures3 {k ts s} (h : Sign3 k ts s) : Produces k ts s := by
  cases h with
  | execution_ctx_this_binding_1 => exact receiverValue
  | funcdecl_name_1 => exact declaredName
  | funcdecl_parameters_1 => exact declaredParams
  | inequality_test_primitive_2 => exact comparison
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
  | execution_ctx_lexical_env_1 => exact lexicalRead
  | execution_ctx_variable_env_1 => exact variableRead
  | execution_ctx_initial_1 => exact initialContext
  | execution_ctx_intro_same_3 => exact sameContext
  | execution_ctx_with_lex_2 => exact lexical
  | execution_ctx_with_lex_same_2 => exact lexicalBoth

theorem signatures4 {k ts s} (h : Sign4 k ts s) : Produces k ts s := by
  cases h with
  | method_of_preftype_1 => exact methodName
  | null_0 => exact nullary r322 (primitive .null)
  | undef_0 => exact nullary r1012 (primitive .undef)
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
  | object_for_array_2 => exact objectSlot r340 "object_define_own_prop_" (by decide) (fun _ _ => rfl)
  | object_new_2 => exact objectNew
  | object_set_class_2 => exact objectClass
  | object_set_extensible_2 => exact objectFlag r363 (fun _ _ => rfl)
  | object_with_extension_2 => exact objectFlag r368 (fun _ _ => rfl)
  | object_set_proto_2 => exact objectPrototype
  | length_1 => exact unary r305 fun x _ _ => integer x.args.length
  | nil_0 => exact nilRule
  | _ => exact unrelated rfl

theorem signatures5 {k ts s} (h : Sign5 k ts s) : Produces k ts s := by
  cases h with
  | prog_vardecl_1 => exact variables
  | ref_name_1 => exact referenceString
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
  | object_with_get_2 => exact objectSlot r369 "object_get_" (by decide) (fun _ _ => rfl)
  | object_with_get_own_property_2 => exact objectSlot r370 "object_get_own_prop_" (by decide) (fun _ _ => rfl)
  | object_with_invokation_4 => exact objectCalls
  | object_write_3 => exact writeObject
  | ref_create_env_loc_3 => exact envRef
  | ref_create_value_3 => exact valueRef
  | res_break_1 => exact breakRes
  | res_continue_1 => exact continueRes
  | res_empty_0 => exact emptyRes
  | res_intro_3 => exact fullRes
  | _ => exact unrelated rfl

theorem signatures6 {k ts s} (h : Sign6 k ts s) : Produces k ts s := by
  cases h with
  | string_of_propname_1 => exact propertyString
  | string_sub_3 => exact clippedString
  | typeof_value_2 => exact namedType
  | object_proto__1 => exact protoValue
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

theorem signatures7 {k ts s} (h : Sign7 k ts s) : Produces k ts s := by
  cases h with
  | object_class__1 => exact classString
  | object_prim_value__1 => exact boxedValue
  | lit0 => exact constantString r0
  | lit1 => exact constantString r1
  | lit2 => exact constantString r2
  | lit3 => exact constantString r3
  | lit4 => exact constantString r4
  | lit5 => exact constantString r5
  | lit6 => exact constantString r6
  | lit7 => exact constantString r7
  | object_extensible__1 => exact flagObjectExtensible
  | _ => exact unrelated rfl

theorem signatures8 {k ts s} (h : Sign8 k ts s) : Produces k ts s := by
  cases h with
  | binary_op_add_0 => exact branch (ts:=[]) (t:=.t_binary_op) r112 rfl rfl rfl
  | binary_op_coma_0 => exact branch (ts:=[]) (t:=.t_binary_op) r113 rfl rfl rfl
  | lit8 => exact constantString r8
  | lit9 => exact constantString r9
  | lit10 => exact constantString r10
  | lit11 => exact constantString r11
  | lit12 => exact constantString r12
  | lit13 => exact constantString r13
  | lit14 => exact constantString r14
  | lit15 => exact constantString r15
  | lit16 => exact constantString r16
  | lit17 => exact constantString r17
  | lit18 => exact constantString r18
  | lit19 => exact constantString r19
  | lit20 => exact constantString r20
  | lit21 => exact constantString r21
  | lit22 => exact constantString r22
  | lit23 => exact constantString r23
  | lit24 => exact constantString r24
  | lit25 => exact constantString r25
  | lit26 => exact constantString r26
  | lit27 => exact constantString r27
  | lit28 => exact constantString r28
  | lit29 => exact constantString r29
  | lit30 => exact constantString r30
  | lit31 => exact constantString r31
  | lit32 => exact constantString r32
  | lit33 => exact constantString r33
  | lit34 => exact constantString r34
  | lit35 => exact constantString r35
  | attributes_accessor_of_1 => exact eraseAccessor
  | attributes_data_of_1 => exact eraseData

theorem signatures9 {k ts s} (h : Sign9 k ts s) : Produces k ts s := by
  cases h with
  | binary_op_disequal_0 => exact branch (ts:=[]) (t:=.t_binary_op) r114 rfl rfl rfl
  | binary_op_equal_0 => exact branch (ts:=[]) (t:=.t_binary_op) r115 rfl rfl rfl
  | binary_op_in_0 => exact branch (ts:=[]) (t:=.t_binary_op) r116 rfl rfl rfl
  | binary_op_instanceof_0 => exact branch (ts:=[]) (t:=.t_binary_op) r117 rfl rfl rfl
  | binary_op_strict_disequal_0 => exact branch (ts:=[]) (t:=.t_binary_op) r118 rfl rfl rfl
  | binary_op_strict_equal_0 => exact branch (ts:=[]) (t:=.t_binary_op) r119 rfl rfl rfl
  | _ => exact unrelated rfl

theorem signatures10 {k ts s} (h : Sign10 k ts s) : Produces k ts s := by
  cases h with
  | expr_access_2 => exact branch (ts:=[.t_expr, .t_expr]) (t:=.t_expr) r194 rfl rfl rfl
  | expr_array_1 => exact branch (ts:=[(.seq (.opt .t_expr))]) (t:=.t_expr) r199 rfl rfl rfl
  | expr_assign_3 => exact branch (ts:=[.t_expr, (.opt .t_binary_op), .t_expr]) (t:=.t_expr) r215 rfl rfl rfl
  | element_stat_1 => exact elementStatement
  | element_func_decl_3 => exact elementFunction
  | env_record_decl_1 => exact decl
  | env_record_object_2 => exact envObject
  | _ => exact unrelated rfl

theorem signatures11 {k ts s} (h : Sign11 k ts s) : Produces k ts s := by
  cases h with
  | expr_binary_op_3 => exact branch (ts:=[.t_expr, .t_binary_op, .t_expr]) (t:=.t_expr) r222 rfl rfl rfl
  | expr_call_2 => exact branch (ts:=[.t_expr, (.seq .t_expr)]) (t:=.t_expr) r232 rfl rfl rfl
  | expr_conditional_3 => exact branch (ts:=[.t_expr, .t_expr, .t_expr]) (t:=.t_expr) r238 rfl rfl rfl
  | expr_function_3 => exact branch (ts:=[(.opt .t_string), (.seq .t_string), .t_funcbody]) (t:=.t_expr) r245 rfl rfl rfl
  | expr_identifier_1 => exact branch (ts:=[.t_string]) (t:=.t_expr) r249 rfl rfl rfl
  | _ => exact unrelated rfl

theorem signatures12 {k ts s} (h : Sign12 k ts s) : Produces k ts s := by
  cases h with
  | expr_literal_1 => exact branch (ts:=[.t_literal]) (t:=.t_expr) r256 rfl rfl rfl
  | expr_member_2 => exact branch (ts:=[.t_expr, .t_string]) (t:=.t_expr) r257 rfl rfl rfl
  | expr_new_2 => exact branch (ts:=[.t_expr, (.seq .t_expr)]) (t:=.t_expr) r258 rfl rfl rfl
  | expr_object_1 => exact branch (ts:=[(.seq (.pair .t_propname .t_propbody))]) (t:=.t_expr) r261 rfl rfl rfl
  | expr_this_0 => exact branch (ts:=[]) (t:=.t_expr) r277 rfl rfl rfl
  | expr_unary_op_2 => exact branch (ts:=[.t_unary_op, .t_expr]) (t:=.t_expr) r280 rfl rfl rfl
  | _ => exact unrelated rfl

theorem signatures13 {k ts s} (h : Sign13 k ts s) : Produces k ts s := by
  cases h with
  | label_string_1 => exact branch (ts:=[.t_string]) (t:=.t_label) r303 rfl rfl rfl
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

theorem signatures14 {k ts s} (h : Sign14 k ts s) : Produces k ts s := by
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

theorem signatures15 {k ts s} (h : Sign15 k ts s) : Produces k ts s := by
  cases h with
  | prim_bool_1 => exact fromFlag
  | prim_null_0 => exact nullary r438 (primitive .null)
  | prim_number_1 => exact fromNumber
  | prim_string_1 => exact fromString
  | prim_undef_0 => exact nullary r441 (primitive .undef)
  | propbody_get_1 => exact branch (ts:=[.t_funcbody]) (t:=.t_propbody) r448 rfl rfl rfl
  | propbody_set_2 => exact branch (ts:=[(.seq .t_string), .t_funcbody]) (t:=.t_propbody) r449 rfl rfl rfl
  | propbody_val_1 => exact branch (ts:=[.t_expr]) (t:=.t_propbody) r450 rfl rfl rfl
  | preftype_number_0 => exact simple (s:=.t_preftype) r433 fun _ => .inr rfl
  | preftype_string_0 => exact simple (s:=.t_preftype) r434 fun _ => .inl rfl
  | prog_intro_2 => exact programRule
  | prealloc_string_proto_value_of_0 => exact preset r431
  | prealloc_throw_type_error_0 => exact preset r432
  | _ => exact unrelated rfl

theorem signatures16 {k ts s} (h : Sign16 k ts s) : Produces k ts s := by
  cases h <;> exact unrelated rfl

theorem signatures17 {k ts s} (h : Sign17 k ts s) : Produces k ts s := by
  cases h <;> exact unrelated rfl

theorem signatures18 {k ts s} (h : Sign18 k ts s) : Produces k ts s := by
  cases h <;> exact unrelated rfl

theorem signatures19 {k ts s} (h : Sign19 k ts s) : Produces k ts s := by
  cases h <;> exact unrelated rfl

theorem signatures20 {k ts s} (h : Sign20 k ts s) : Produces k ts s := by
  cases h <;> exact unrelated rfl

theorem signatures21 {k ts s} (h : Sign21 k ts s) : Produces k ts s := by
  cases h <;> exact unrelated rfl

theorem signatures22 {k ts s} (h : Sign22 k ts s) : Produces k ts s := by
  cases h <;> exact unrelated rfl

theorem signatures23 {k ts s} (h : Sign23 k ts s) : Produces k ts s := by
  cases h <;> exact unrelated rfl

theorem signatures24 {k ts s} (h : Sign24 k ts s) : Produces k ts s := by
  cases h <;> exact unrelated rfl

theorem signatures25 {k ts s} (h : Sign25 k ts s) : Produces k ts s := by
  cases h <;> exact unrelated rfl

theorem signatures26 {k ts s} (h : Sign26 k ts s) : Produces k ts s := by
  cases h <;> exact unrelated rfl

theorem signatures27 {k ts s} (h : Sign27 k ts s) : Produces k ts s := by
  cases h with
  | spec_to_boolean_0 => exact simple (s:=.t_conv) r863 (fun _ => ⟨"spec_to_boolean",rfl,by decide⟩)
  | _ => exact unrelated rfl

theorem signatures28 {k ts s} (h : Sign28 k ts s) : Produces k ts s := by
  cases h with
  | stat_block_1 => exact branch (ts:=[(.seq .t_stat)]) (t:=.t_stat) r904 rfl rfl rfl
  | stat_break_1 => exact branch (ts:=[.t_label]) (t:=.t_stat) r907 rfl rfl rfl
  | stat_continue_1 => exact branch (ts:=[.t_label]) (t:=.t_stat) r908 rfl rfl rfl
  | stat_debugger_0 => exact branch (ts:=[]) (t:=.t_stat) r909 rfl rfl rfl
  | stat_do_while_3 => exact branch (ts:=[(.seq .t_label), .t_stat, .t_expr]) (t:=.t_stat) r910 rfl rfl rfl
  | spec_to_number_0 => exact simple (s:=.t_conv) r890 (fun _ => ⟨"spec_to_number",rfl,by decide⟩)
  | spec_to_object_0 => exact simple (s:=.t_conv) r893 (fun _ => ⟨"spec_to_object",rfl,by decide⟩)
  | spec_to_primitive_auto_0 => exact simple (s:=.t_conv) r896 (fun _ => ⟨"spec_to_primitive_auto",rfl,by decide⟩)
  | spec_to_int32_0 => exact simple (s:=.t_specfn) r885 (fun _ => ⟨"spec_to_int32",rfl,by decide⟩)
  | spec_to_uint32_0 => exact simple (s:=.t_specfn) r900 (fun _ => ⟨"spec_to_uint32",rfl,by decide⟩)
  | _ => exact unrelated rfl

theorem signatures29 {k ts s} (h : Sign29 k ts s) : Produces k ts s := by
  cases h with
  | stat_expr_1 => exact branch (ts:=[.t_expr]) (t:=.t_stat) r918 rfl rfl rfl
  | stat_for_5 => exact branch (ts:=[(.seq .t_label), (.opt .t_expr), (.opt .t_expr), (.opt .t_expr), .t_stat]) (t:=.t_stat) r920 rfl rfl rfl
  | stat_for_var_5 => exact forVariable
  | stat_if_3 => exact branch (ts:=[.t_expr, .t_stat, (.opt .t_stat)]) (t:=.t_stat) r932 rfl rfl rfl
  | stat_label_2 => exact branch (ts:=[.t_string, .t_stat]) (t:=.t_stat) r934 rfl rfl rfl
  | stat_return_1 => exact branch (ts:=[(.opt .t_expr)]) (t:=.t_stat) r936 rfl rfl rfl
  | stat_switch_3 => exact switchStatement
  | _ => exact unrelated rfl

theorem signatures30 {k ts s} (h : Sign30 k ts s) : Produces k ts s := by
  cases h with
  | stat_throw_1 => exact branch (ts:=[.t_expr]) (t:=.t_stat) r960 rfl rfl rfl
  | stat_try_3 => exact branch (ts:=[.t_stat, (.opt (.pair .t_string .t_stat)), (.opt .t_stat)]) (t:=.t_stat) r962 rfl rfl rfl
  | stat_var_decl_1 => exact variableStatement
  | stat_while_3 => exact branch (ts:=[(.seq .t_label), .t_expr, .t_stat]) (t:=.t_stat) r974 rfl rfl rfl
  | _ => exact unrelated rfl

theorem signatures31 {k ts s} (h : Sign31 k ts s) : Produces k ts s := by
  cases h with
  | stat_with_2 => exact branch (ts:=[.t_expr, .t_stat]) (t:=.t_stat) r981 rfl rfl rfl
  | switchbody_nodefault_1 => exact branch (ts:=[(.seq .t_switchclause)]) (t:=.t_switchbody) r990 rfl rfl rfl
  | switchbody_withdefault_3 => exact branch (ts:=[(.seq .t_switchclause), (.seq .t_stat), (.seq .t_switchclause)]) (t:=.t_switchbody) r991 rfl rfl rfl
  | switchclause_intro_2 => exact branch (ts:=[.t_expr, (.seq .t_stat)]) (t:=.t_switchclause) r992 rfl rfl rfl
  | unary_op_add_0 => exact branch (ts:=[]) (t:=.t_unary_op) r1005 rfl rfl rfl
  | unary_op_bitwise_not_0 => exact branch (ts:=[]) (t:=.t_unary_op) r1006 rfl rfl rfl
  | unary_op_delete_0 => exact branch (ts:=[]) (t:=.t_unary_op) r1007 rfl rfl rfl
  | unary_op_neg_0 => exact branch (ts:=[]) (t:=.t_unary_op) r1008 rfl rfl rfl
  | unary_op_not_0 => exact branch (ts:=[]) (t:=.t_unary_op) r1009 rfl rfl rfl
  | unary_op_typeof_0 => exact branch (ts:=[]) (t:=.t_unary_op) r1010 rfl rfl rfl
  | unary_op_void_0 => exact branch (ts:=[]) (t:=.t_unary_op) r1011 rfl rfl rfl
  | value_object_1 => exact objectValue
  | value_prim_1 => exact primitiveValue
  | alt3 => exact joinedString r41 (fun _ _ => rfl)
  | apply_2 => exact applyUnary
  | apply_3 => exact applyNumbers
  | alt2 => exact applyInts
  | _ => exact unrelated rfl

theorem signatures {k ts s} (sig : Signature k ts s) : Produces k ts s := by
  cases sig with
  | group0 h => exact signatures0 h
  | group1 h => exact signatures1 h
  | group2 h => exact signatures2 h
  | group3 h => exact signatures3 h
  | group4 h => exact signatures4 h
  | group5 h => exact signatures5 h
  | group6 h => exact signatures6 h
  | group7 h => exact signatures7 h
  | group8 h => exact signatures8 h
  | group9 h => exact signatures9 h
  | group10 h => exact signatures10 h
  | group11 h => exact signatures11 h
  | group12 h => exact signatures12 h
  | group13 h => exact signatures13 h
  | group14 h => exact signatures14 h
  | group15 h => exact signatures15 h
  | group16 h => exact signatures16 h
  | group17 h => exact signatures17 h
  | group18 h => exact signatures18 h
  | group19 h => exact signatures19 h
  | group20 h => exact signatures20 h
  | group21 h => exact signatures21 h
  | group22 h => exact signatures22 h
  | group23 h => exact signatures23 h
  | group24 h => exact signatures24 h
  | group25 h => exact signatures25 h
  | group26 h => exact signatures26 h
  | group27 h => exact signatures27 h
  | group28 h => exact signatures28 h
  | group29 h => exact signatures29 h
  | group30 h => exact signatures30 h
  | group31 h => exact signatures31 h

theorem changedRecord {o p : Objects.Object} {c m : T}
    (old : Stable .t_object (.node "object" [.obj o,c,m])) :
    Stable .t_object (.node "object" [.obj p,c,m]) := by
  intro clean
  have ok : (T.node "object" [.obj o,c,m]).ok = true := by simpa [T.ok] using clean
  exact (old ok).modified (fun _ => p)

theorem typed {a x} (h : Has a x) : Stable a x := by
  induction h using Has.rec (motive_2 := fun ts xs _ => Many ts xs) with
  | apply sig _ h => exact signatures sig h
  | first _ h => exact (h.2 _ _ rfl).1
  | second _ h => exact (h.2 _ _ rfl).2
  | unbox _ h => exact h.2 _ (List.mem_singleton_self _)
  | member _ pos h => exact h.2 _ pos
    -- The sequence stores its elements even if the full list isn't clean.
  | utf16 u _ => exact unitString u
  | statForIn _ _ _ _ l a b t => exact forInStatement l a b t
  | statForInVar _ _ _ _ _ l n i e t => exact forInVariable l n i e t
  | name _ h => exact textProperty rfl h
  | stringName _ h => exact textProperty rfl h
  | numberName _ h => exact numericProperty h
  | nullary => exact fun _ => Scanned.atom _
  | unop _ _ => exact fun _ => Scanned.atom _
  | binop _ _ => exact fun _ => Scanned.atom _
  | astBool b => exact fun _ => .inr ⟨_,.flag b,rfl,rfl⟩
  | astNumber _ num => exact literalNumber num
  | astNull => exact fun _ => .inl rfl
  | decl _ _ _ name params body => exact declaration _ _ _ name params body
  | readObj _ _ found state _ => exact fun _ => Frame.objectAt state found
  | readEnv _ _ found state _ => exact Frame.envAt state found
  | objPart _ row => exact fun _ => fromEnv row
  | objectId i => exact fun _ => ⟨i,rfl⟩
  | builtin _ h => exact h
  | allocated i _ => exact fun _ => ⟨i,rfl⟩
  | native s seen =>
    simp at seen
    rcases seen with rfl|rfl <;> exact fun _ => ⟨_,rfl,by decide⟩
  | objectUpdate _ _ _ h _ _ => exact changedRecord h
  | objectRemove _ _ h _ => exact changedRecord h
  | own _ _ _ => exact makeAttr _
  | fields f => exact field f
  | integer i => exact integer i
  | number n => exact number n
  | unary b => cases b <;> exact fun _ => ⟨_,rfl,by decide⟩
  | math _ member => exact fun _ => ⟨List.Mem.tail _ member,rfl⟩
  | bits _ member => exact fun _ => ⟨member,rfl⟩
  | data v w e c => exact makeData v w e c
  | accessor g s e c => exact makeAccessor g s e c
  | nil => exact .nil
  | cons _ _ x t => exact .cons x t
  | _ => exact True.intro

theorem stringFits (x : E .t_string) (ok : x.val.ok = true) : Site.Fits x := by
  obtain ⟨u,eq⟩ := typed x.property ok
  unfold Site.Fits
  rw [eq]
  exact Site.stringRep u

theorem primitiveFits (x : E .t_prim) (ok : x.val.ok = true) : Site.Fits x := by
  obtain ⟨d,eq⟩ := typed x.property ok
  unfold Site.Fits
  rw [eq]
  exact Site.primRep d

theorem valueFits (x : E .t_value) (ok : x.val.ok = true) : Site.Fits x := by
  obtain ⟨v,eq⟩ := typed x.property ok
  unfold Site.Fits
  rw [eq]
  exact Rep.value v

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
