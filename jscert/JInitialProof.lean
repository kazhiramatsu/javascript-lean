import JStoreProof
namespace JsProof.JSCert.Typed.Total
open Concrete
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
open Values Objects
private def shadow0 := modify (setSlots (nativeFn (pre "prealloc_throw_type_error") false (builtin (pre "prealloc_function_proto") (text "Function") [("length", num (.ofNat 0), false)])) [("object_scope_",present rootLex),("object_formal_parameters_",present nilV)]) (fun a => {a with extensible := false})
private def shadow1 := nativeFn (pre "prealloc_global_eval") false (builtin (pre "prealloc_function_proto") (text "Function") [("length", num (.ofNat 1), false)])
private def shadow2 := nativeFn (pre "prealloc_global_parse_int") false (builtin (pre "prealloc_function_proto") (text "Function") [("length", num (.ofNat 2), false)])
private def shadow3 := nativeFn (pre "prealloc_global_parse_float") false (builtin (pre "prealloc_function_proto") (text "Function") [("length", num (.ofNat 1), false)])
private def shadow4 := nativeFn (pre "prealloc_global_is_nan") false (builtin (pre "prealloc_function_proto") (text "Function") [("length", num (.ofNat 1), false)])
private def shadow5 := nativeFn (pre "prealloc_global_is_finite") false (builtin (pre "prealloc_function_proto") (text "Function") [("length", num (.ofNat 1), false)])
private def shadow6 := nativeFn (pre "prealloc_global_decode_uri") false (builtin (pre "prealloc_function_proto") (text "Function") [("length", num (.ofNat 1), false)])
private def shadow7 := nativeFn (pre "prealloc_global_decode_uri_component") false (builtin (pre "prealloc_function_proto") (text "Function") [("length", num (.ofNat 1), false)])
private def shadow8 := nativeFn (pre "prealloc_global_encode_uri") false (builtin (pre "prealloc_function_proto") (text "Function") [("length", num (.ofNat 1), false)])
private def shadow9 := nativeFn (pre "prealloc_global_encode_uri_component") false (builtin (pre "prealloc_function_proto") (text "Function") [("length", num (.ofNat 1), false)])
private def shadow10 := nativeFn (pre "prealloc_object_get_proto_of") false (builtin (pre "prealloc_function_proto") (text "Function") [("length", num (.ofNat 1), false)])
private def shadow11 := nativeFn (pre "prealloc_object_get_own_prop_descriptor") false (builtin (pre "prealloc_function_proto") (text "Function") [("length", num (.ofNat 1), false)])
private def shadow12 := nativeFn (pre "prealloc_object_get_own_prop_name") false (builtin (pre "prealloc_function_proto") (text "Function") [("length", num (.ofNat 1), false)])
private def shadow13 := nativeFn (pre "prealloc_object_create") false (builtin (pre "prealloc_function_proto") (text "Function") [("length", num (.ofNat 2), false)])
private def shadow14 := nativeFn (pre "prealloc_object_define_prop") false (builtin (pre "prealloc_function_proto") (text "Function") [("length", num (.ofNat 3), false)])
private def shadow15 := nativeFn (pre "prealloc_object_define_props") false (builtin (pre "prealloc_function_proto") (text "Function") [("length", num (.ofNat 2), false)])
private def shadow16 := nativeFn (pre "prealloc_object_seal") false (builtin (pre "prealloc_function_proto") (text "Function") [("length", num (.ofNat 1), false)])
private def shadow17 := nativeFn (pre "prealloc_object_freeze") false (builtin (pre "prealloc_function_proto") (text "Function") [("length", num (.ofNat 1), false)])
private def shadow18 := nativeFn (pre "prealloc_object_prevent_extensions") false (builtin (pre "prealloc_function_proto") (text "Function") [("length", num (.ofNat 1), false)])
private def shadow19 := nativeFn (pre "prealloc_object_is_sealed") false (builtin (pre "prealloc_function_proto") (text "Function") [("length", num (.ofNat 1), false)])
private def shadow20 := nativeFn (pre "prealloc_object_is_frozen") false (builtin (pre "prealloc_function_proto") (text "Function") [("length", num (.ofNat 1), false)])
private def shadow21 := nativeFn (pre "prealloc_object_is_extensible") false (builtin (pre "prealloc_function_proto") (text "Function") [("length", num (.ofNat 1), false)])
private def shadow22 := nativeFn (pre "prealloc_object_proto_to_string") false (builtin (pre "prealloc_function_proto") (text "Function") [("length", num (.ofNat 0), false)])
private def shadow23 := nativeFn (pre "prealloc_object_proto_value_of") false (builtin (pre "prealloc_function_proto") (text "Function") [("length", num (.ofNat 0), false)])
private def shadow24 := nativeFn (pre "prealloc_object_proto_has_own_prop") false (builtin (pre "prealloc_function_proto") (text "Function") [("length", num (.ofNat 0), false)])
private def shadow25 := nativeFn (pre "prealloc_object_proto_is_prototype_of") false (builtin (pre "prealloc_function_proto") (text "Function") [("length", num (.ofNat 1), false)])
private def shadow26 := nativeFn (pre "prealloc_object_proto_prop_is_enumerable") false (builtin (pre "prealloc_function_proto") (text "Function") [("length", num (.ofNat 1), false)])
private def shadow27 := nativeFn (pre "prealloc_function_proto_to_string") false (builtin (pre "prealloc_function_proto") (text "Function") [("length", num (.ofNat 0), false)])
private def shadow28 := nativeFn (pre "prealloc_function_proto_call") false (builtin (pre "prealloc_function_proto") (text "Function") [("length", num (.ofNat 1), false)])
private def shadow29 := nativeFn (pre "prealloc_function_proto_bind") false (builtin (pre "prealloc_function_proto") (text "Function") [("length", num (.ofNat 1), false)])
private def shadow30 := nativeFn (pre "prealloc_function_proto_apply") false (builtin (pre "prealloc_function_proto") (text "Function") [("length", num (.ofNat 2), false)])
private def shadow31 := nativeFn (pre "prealloc_array_is_array") false (builtin (pre "prealloc_function_proto") (text "Function") [("length", num (.ofNat 1), false)])
private def shadow32 := nativeFn (pre "prealloc_array_proto_to_string") false (builtin (pre "prealloc_function_proto") (text "Function") [("length", num (.ofNat 0), false)])
private def shadow33 := nativeFn (pre "prealloc_array_proto_join") false (builtin (pre "prealloc_function_proto") (text "Function") [("length", num (.ofNat 1), false)])
private def shadow34 := nativeFn (pre "prealloc_array_proto_pop") false (builtin (pre "prealloc_function_proto") (text "Function") [("length", num (.ofNat 0), false)])
private def shadow35 := nativeFn (pre "prealloc_array_proto_push") false (builtin (pre "prealloc_function_proto") (text "Function") [("length", num (.ofNat 1), false)])
private def shadow36 := nativeFn (pre "prealloc_string_proto_to_string") false (builtin (pre "prealloc_function_proto") (text "Function") [("length", num (.ofNat 0), false)])
private def shadow37 := nativeFn (pre "prealloc_string_proto_value_of") false (builtin (pre "prealloc_function_proto") (text "Function") [("length", num (.ofNat 0), false)])
private def shadow38 := nativeFn (pre "prealloc_bool_proto_to_string") false (builtin (pre "prealloc_function_proto") (text "Function") [("length", num (.ofNat 0), false)])
private def shadow39 := nativeFn (pre "prealloc_bool_proto_value_of") false (builtin (pre "prealloc_function_proto") (text "Function") [("length", num (.ofNat 0), false)])
private def shadow40 := nativeFn (pre "prealloc_number_proto_to_string") false (builtin (pre "prealloc_function_proto") (text "Function") [("length", num (.ofNat 0), false)])
private def shadow41 := nativeFn (pre "prealloc_number_proto_value_of") false (builtin (pre "prealloc_function_proto") (text "Function") [("length", num (.ofNat 0), false)])
private def shadow42 := nativeFn (pre "prealloc_error_proto_to_string") false (builtin (pre "prealloc_function_proto") (text "Function") [("length", num (.ofNat 0), false)])
private def shadow43 := builtin (pre "prealloc_object_proto") (text "Global") [("NaN", num .nan, false), ("Infinity", num .posInfinity, false), ("undefined", undef, false), ("eval", pre "prealloc_global_eval", true), ("parseInt", pre "prealloc_global_parse_int", true), ("parseFloat", pre "prealloc_global_parse_float", true), ("isNaN", pre "prealloc_global_is_nan", true), ("isFinite", pre "prealloc_global_is_finite", true), ("decodeURI", pre "prealloc_global_decode_uri", true), ("decodeURIComponent", pre "prealloc_global_decode_uri_component", true), ("encodeURI", pre "prealloc_global_encode_uri", true), ("encodeURIComponent", pre "prealloc_global_encode_uri_component", true), ("Object", pre "prealloc_object", true), ("Function", pre "prealloc_function", true), ("Array", pre "prealloc_array", true), ("String", pre "prealloc_string", true), ("Boolean", pre "prealloc_bool", true), ("Number", pre "prealloc_number", true), ("Math", pre "prealloc_math", true), ("Date", pre "prealloc_date", true), ("RegExp", pre "prealloc_regexp", true), ("Error", pre "prealloc_error", true), ("EvalError", pre "prealloc_native_error_eval", true), ("RangeError", pre "prealloc_native_error_range", true), ("ReferenceError", pre "prealloc_native_error_ref", true), ("SyntaxError", pre "prealloc_native_error_syntax", true), ("TypeError", pre "prealloc_native_error_type", true), ("URIError", pre "prealloc_native_error_uri", true), ("JSON", pre "prealloc_json", true)]
private def shadow44 := nativeFn (pre "prealloc_object") true (builtin (pre "prealloc_function_proto") (text "Function") [("prototype", pre "prealloc_object_proto", false), ("getPrototypeOf", pre "prealloc_object_get_proto_of", true), ("getOwnPropertyDescriptor", pre "prealloc_object_get_own_prop_descriptor", true), ("getOwnPropertyNames", pre "prealloc_object_get_own_prop_name", true), ("create", pre "prealloc_object_create", true), ("defineProperty", pre "prealloc_object_define_prop", true), ("defineProperties", pre "prealloc_object_define_props", true), ("seal", pre "prealloc_object_seal", true), ("freeze", pre "prealloc_object_freeze", true), ("preventExtensions", pre "prealloc_object_prevent_extensions", true), ("isSealed", pre "prealloc_object_is_sealed", true), ("isFrozen", pre "prealloc_object_is_frozen", true), ("isExtensible", pre "prealloc_object_is_extensible", true), ("length", num (.ofNat 1), false)])
private def shadow45 := builtin (nullV) (text "Object") [("constructor", pre "prealloc_object", true), ("toString", pre "prealloc_object_proto_to_string", true), ("valueOf", pre "prealloc_object_proto_value_of", true), ("hasOwnProperty", pre "prealloc_object_proto_has_own_prop", true), ("isPrototypeOf", pre "prealloc_object_proto_is_prototype_of", true), ("propertyIsEnumerable", pre "prealloc_object_proto_prop_is_enumerable", true)]
private def shadow46 := nativeFn (pre "prealloc_bool") true (builtin (pre "prealloc_function_proto") (text "Function") [("prototype", pre "prealloc_bool_proto", false), ("length", num (.ofNat 1), false)])
private def shadow47 := setSlot (builtin (pre "prealloc_object_proto") (text "Boolean") [("constructor", pre "prealloc_bool", true), ("toString", pre "prealloc_bool_proto_to_string", true), ("valueOf", pre "prealloc_bool_proto_value_of", true)]) "object_prim_value_" (present (no))
private def shadow48 := nativeFn (pre "prealloc_number") true (builtin (pre "prealloc_function_proto") (text "Function") [("prototype", pre "prealloc_number_proto", false), ("NaN", num .nan, false), ("NEGATIVE_INFINITY", num .negInfinity, false), ("POSITIVE_INFINITY", num .posInfinity, false), ("MAX_VALUE", num (.ofBits 0x7fefffffffffffff), false), ("MIN_VALUE", num (.ofBits 1), false), ("length", num (.ofNat 1), false)])
private def shadow49 := setSlot (builtin (pre "prealloc_object_proto") (text "Number") [("constructor", pre "prealloc_number", true), ("toString", pre "prealloc_number_proto_to_string", true), ("valueOf", pre "prealloc_number_proto_value_of", true)]) "object_prim_value_" (present (num .posZero))
private def shadow50 := nativeFn (pre "prealloc_function") true (builtin (pre "prealloc_function_proto") (text "Function") [("prototype", pre "prealloc_function_proto", false), ("length", num (.ofNat 1), false)])
private def shadow51 := nativeFn (pre "prealloc_function_proto") false (builtin (pre "prealloc_object_proto") (text "Function") [("constructor", pre "prealloc_function", true), ("toString", pre "prealloc_function_proto_to_string", true), ("apply", pre "prealloc_function_proto_apply", true), ("call", pre "prealloc_function_proto_call", true), ("bind", pre "prealloc_function_proto_bind", true), ("length", num .posZero, false)])
private def shadow52 := nativeFn (pre "prealloc_array") true (builtin (pre "prealloc_function_proto") (text "Function") [("prototype", pre "prealloc_array_proto", false), ("isArray", pre "prealloc_array_is_array", true), ("length", num (.ofNat 1), false), ("length", num (.ofNat 1), false)])
private def shadow53 := builtin (pre "prealloc_object_proto") (text "Array") [("constructor", pre "prealloc_array", true), ("toString", pre "prealloc_array_proto_to_string", true), ("join", pre "prealloc_array_proto_join", true), ("pop", pre "prealloc_array_proto_pop", true), ("push", pre "prealloc_array_proto_push", true), ("length", num (.ofNat 0), false)]
private def shadow54 := nativeFn (pre "prealloc_string") true (builtin (pre "prealloc_function_proto") (text "Function") [("prototype", pre "prealloc_string_proto", false), ("length", num (.ofNat 1), false)])
private def shadow55 := setSlot (builtin (pre "prealloc_object_proto") (text "String") [("constructor", pre "prealloc_string", true), ("toString", pre "prealloc_string_proto_to_string", true), ("valueOf", pre "prealloc_string_proto_value_of", true)]) "object_prim_value_" (present (text ""))
private def shadow56 := builtin (pre "prealloc_object_proto") (text "Math") [("PI", num (.ofBits 0x400921fb54442d18), false), ("E", num (.ofBits 0x4005bf0a8b145769), false), ("LN2", num (.ofBits 0x3fe62e42fefa39ef), false)]
private def shadow57 := nativeFn (pre "prealloc_date") true (builtin (pre "prealloc_function_proto") (text "Function") [("length", num (.ofNat 1), false)])
private def shadow58 := nativeFn (pre "prealloc_regexp") true (builtin (pre "prealloc_function_proto") (text "Function") [("length", num (.ofNat 1), false)])
private def shadow59 := builtin (pre "prealloc_object_proto") (text "Error") [("constructor", pre "prealloc_error", true), ("name", text "Error", true), ("message", text "", true), ("toString", pre "prealloc_error_proto_to_string", true)]
private def shadow60 := builtin (pre "prealloc_error_proto") (text "Error") [("constructor", pre "prealloc_native_error_eval", true), ("name", text "EvalError", true), ("message", text "", true)]
private def shadow61 := builtin (pre "prealloc_error_proto") (text "Error") [("constructor", pre "prealloc_native_error_range", true), ("name", text "RangeError", true), ("message", text "", true)]
private def shadow62 := builtin (pre "prealloc_error_proto") (text "Error") [("constructor", pre "prealloc_native_error_ref", true), ("name", text "ReferenceError", true), ("message", text "", true)]
private def shadow63 := builtin (pre "prealloc_error_proto") (text "Error") [("constructor", pre "prealloc_native_error_syntax", true), ("name", text "SyntaxError", true), ("message", text "", true)]
private def shadow64 := builtin (pre "prealloc_error_proto") (text "Error") [("constructor", pre "prealloc_native_error_type", true), ("name", text "TypeError", true), ("message", text "", true)]
private def shadow65 := builtin (pre "prealloc_error_proto") (text "Error") [("constructor", pre "prealloc_native_error_uri", true), ("name", text "URIError", true), ("message", text "", true)]
private def shadow66 := nativeFn (pre "prealloc_error") true (builtin (pre "prealloc_function_proto") (text "Function") [("prototype", pre "prealloc_error_proto", false), ("length", num (.ofNat 1), false)])
private def shadow67 := nativeFn (pre "prealloc_native_error_eval") true (builtin (pre "prealloc_function_proto") (text "Function") [("prototype", pre "prealloc_native_error_proto_eval", false), ("length", num (.ofNat 1), false)])
private def shadow68 := nativeFn (pre "prealloc_native_error_range") true (builtin (pre "prealloc_function_proto") (text "Function") [("prototype", pre "prealloc_native_error_proto_range", false), ("length", num (.ofNat 1), false)])
private def shadow69 := nativeFn (pre "prealloc_native_error_ref") true (builtin (pre "prealloc_function_proto") (text "Function") [("prototype", pre "prealloc_native_error_proto_ref", false), ("length", num (.ofNat 1), false)])
private def shadow70 := nativeFn (pre "prealloc_native_error_syntax") true (builtin (pre "prealloc_function_proto") (text "Function") [("prototype", pre "prealloc_native_error_proto_syntax", false), ("length", num (.ofNat 1), false)])
private def shadow71 := nativeFn (pre "prealloc_native_error_type") true (builtin (pre "prealloc_function_proto") (text "Function") [("prototype", pre "prealloc_native_error_proto_type", false), ("length", num (.ofNat 1), false)])
private def shadow72 := nativeFn (pre "prealloc_native_error_uri") true (builtin (pre "prealloc_function_proto") (text "Function") [("prototype", pre "prealloc_native_error_proto_uri", false), ("length", num (.ofNat 1), false)])
private def shadow73 := builtin (pre "prealloc_object_proto") (text "JSON") []
private def shadowObjects0 : List (T) := [
  pair (pre "prealloc_throw_type_error") shadow0,
  pair (pre "prealloc_global_eval") shadow1,
  pair (pre "prealloc_global_parse_int") shadow2,
  pair (pre "prealloc_global_parse_float") shadow3,
  pair (pre "prealloc_global_is_nan") shadow4,
  pair (pre "prealloc_global_is_finite") shadow5,
  pair (pre "prealloc_global_decode_uri") shadow6,
  pair (pre "prealloc_global_decode_uri_component") shadow7,
  pair (pre "prealloc_global_encode_uri") shadow8,
  pair (pre "prealloc_global_encode_uri_component") shadow9,
  pair (pre "prealloc_object_get_proto_of") shadow10,
  pair (pre "prealloc_object_get_own_prop_descriptor") shadow11,
  pair (pre "prealloc_object_get_own_prop_name") shadow12,
  pair (pre "prealloc_object_create") shadow13,
  pair (pre "prealloc_object_define_prop") shadow14,
  pair (pre "prealloc_object_define_props") shadow15,
  pair (pre "prealloc_object_seal") shadow16,
  pair (pre "prealloc_object_freeze") shadow17,
  pair (pre "prealloc_object_prevent_extensions") shadow18,
  pair (pre "prealloc_object_is_sealed") shadow19,
  pair (pre "prealloc_object_is_frozen") shadow20,
  pair (pre "prealloc_object_is_extensible") shadow21,
  pair (pre "prealloc_object_proto_to_string") shadow22,
  pair (pre "prealloc_object_proto_value_of") shadow23,
  pair (pre "prealloc_object_proto_has_own_prop") shadow24,
  pair (pre "prealloc_object_proto_is_prototype_of") shadow25]
private def shadowObjects26 : List (T) := [
  pair (pre "prealloc_object_proto_prop_is_enumerable") shadow26,
  pair (pre "prealloc_function_proto_to_string") shadow27,
  pair (pre "prealloc_function_proto_call") shadow28,
  pair (pre "prealloc_function_proto_bind") shadow29,
  pair (pre "prealloc_function_proto_apply") shadow30,
  pair (pre "prealloc_array_is_array") shadow31,
  pair (pre "prealloc_array_proto_to_string") shadow32,
  pair (pre "prealloc_array_proto_join") shadow33,
  pair (pre "prealloc_array_proto_pop") shadow34,
  pair (pre "prealloc_array_proto_push") shadow35,
  pair (pre "prealloc_string_proto_to_string") shadow36,
  pair (pre "prealloc_string_proto_value_of") shadow37,
  pair (pre "prealloc_bool_proto_to_string") shadow38,
  pair (pre "prealloc_bool_proto_value_of") shadow39,
  pair (pre "prealloc_number_proto_to_string") shadow40,
  pair (pre "prealloc_number_proto_value_of") shadow41,
  pair (pre "prealloc_error_proto_to_string") shadow42,
  pair (pre "prealloc_global") shadow43,
  pair (pre "prealloc_object") shadow44,
  pair (pre "prealloc_object_proto") shadow45,
  pair (pre "prealloc_bool") shadow46,
  pair (pre "prealloc_bool_proto") shadow47,
  pair (pre "prealloc_number") shadow48,
  pair (pre "prealloc_number_proto") shadow49,
  pair (pre "prealloc_function") shadow50,
  pair (pre "prealloc_function_proto") shadow51]
private def shadowObjects52 : List (T) := [
  pair (pre "prealloc_array") shadow52,
  pair (pre "prealloc_array_proto") shadow53,
  pair (pre "prealloc_string") shadow54,
  pair (pre "prealloc_string_proto") shadow55,
  pair (pre "prealloc_math") shadow56,
  pair (pre "prealloc_date") shadow57,
  pair (pre "prealloc_regexp") shadow58,
  pair (pre "prealloc_error_proto") shadow59,
  pair (pre "prealloc_native_error_proto_eval") shadow60,
  pair (pre "prealloc_native_error_proto_range") shadow61,
  pair (pre "prealloc_native_error_proto_ref") shadow62,
  pair (pre "prealloc_native_error_proto_syntax") shadow63,
  pair (pre "prealloc_native_error_proto_type") shadow64,
  pair (pre "prealloc_native_error_proto_uri") shadow65,
  pair (pre "prealloc_error") shadow66,
  pair (pre "prealloc_native_error_eval") shadow67,
  pair (pre "prealloc_native_error_range") shadow68,
  pair (pre "prealloc_native_error_ref") shadow69,
  pair (pre "prealloc_native_error_syntax") shadow70,
  pair (pre "prealloc_native_error_type") shadow71,
  pair (pre "prealloc_native_error_uri") shadow72,
  pair (pre "prealloc_json") shadow73]
def shadowObjects := shadowObjects0 ++ shadowObjects26 ++ shadowObjects52

theorem object_0 : IsObj shadow0 := by
  unfold shadow0
  apply IsObj.modified
  apply IsObj.slots
  case hx => simp [present,rootLex,globalEnv,ls,nilV,goodAtom,T.ok]
  apply nativeOK
  · apply preOk; decide +kernel
  apply builtinOK
  · simp [text,units,T.ok]
  · decide +kernel
theorem object_1 : IsObj shadow1 := by
  unfold shadow1
  apply nativeOK
  · apply preOk; decide +kernel
  apply builtinOK
  · simp [text,units,T.ok]
  · decide +kernel
theorem object_2 : IsObj shadow2 := by
  unfold shadow2
  apply nativeOK
  · apply preOk; decide +kernel
  apply builtinOK
  · simp [text,units,T.ok]
  · decide +kernel
theorem object_3 : IsObj shadow3 := by
  unfold shadow3
  apply nativeOK
  · apply preOk; decide +kernel
  apply builtinOK
  · simp [text,units,T.ok]
  · decide +kernel
theorem object_4 : IsObj shadow4 := by
  unfold shadow4
  apply nativeOK
  · apply preOk; decide +kernel
  apply builtinOK
  · simp [text,units,T.ok]
  · decide +kernel
theorem object_5 : IsObj shadow5 := by
  unfold shadow5
  apply nativeOK
  · apply preOk; decide +kernel
  apply builtinOK
  · simp [text,units,T.ok]
  · decide +kernel
theorem object_6 : IsObj shadow6 := by
  unfold shadow6
  apply nativeOK
  · apply preOk; decide +kernel
  apply builtinOK
  · simp [text,units,T.ok]
  · decide +kernel
theorem object_7 : IsObj shadow7 := by
  unfold shadow7
  apply nativeOK
  · apply preOk; decide +kernel
  apply builtinOK
  · simp [text,units,T.ok]
  · decide +kernel
theorem object_8 : IsObj shadow8 := by
  unfold shadow8
  apply nativeOK
  · apply preOk; decide +kernel
  apply builtinOK
  · simp [text,units,T.ok]
  · decide +kernel
theorem object_9 : IsObj shadow9 := by
  unfold shadow9
  apply nativeOK
  · apply preOk; decide +kernel
  apply builtinOK
  · simp [text,units,T.ok]
  · decide +kernel
theorem object_10 : IsObj shadow10 := by
  unfold shadow10
  apply nativeOK
  · apply preOk; decide +kernel
  apply builtinOK
  · simp [text,units,T.ok]
  · decide +kernel
theorem object_11 : IsObj shadow11 := by
  unfold shadow11
  apply nativeOK
  · apply preOk; decide +kernel
  apply builtinOK
  · simp [text,units,T.ok]
  · decide +kernel
theorem object_12 : IsObj shadow12 := by
  unfold shadow12
  apply nativeOK
  · apply preOk; decide +kernel
  apply builtinOK
  · simp [text,units,T.ok]
  · decide +kernel
theorem object_13 : IsObj shadow13 := by
  unfold shadow13
  apply nativeOK
  · apply preOk; decide +kernel
  apply builtinOK
  · simp [text,units,T.ok]
  · decide +kernel
theorem object_14 : IsObj shadow14 := by
  unfold shadow14
  apply nativeOK
  · apply preOk; decide +kernel
  apply builtinOK
  · simp [text,units,T.ok]
  · decide +kernel
theorem object_15 : IsObj shadow15 := by
  unfold shadow15
  apply nativeOK
  · apply preOk; decide +kernel
  apply builtinOK
  · simp [text,units,T.ok]
  · decide +kernel
theorem object_16 : IsObj shadow16 := by
  unfold shadow16
  apply nativeOK
  · apply preOk; decide +kernel
  apply builtinOK
  · simp [text,units,T.ok]
  · decide +kernel
theorem object_17 : IsObj shadow17 := by
  unfold shadow17
  apply nativeOK
  · apply preOk; decide +kernel
  apply builtinOK
  · simp [text,units,T.ok]
  · decide +kernel
theorem object_18 : IsObj shadow18 := by
  unfold shadow18
  apply nativeOK
  · apply preOk; decide +kernel
  apply builtinOK
  · simp [text,units,T.ok]
  · decide +kernel
theorem object_19 : IsObj shadow19 := by
  unfold shadow19
  apply nativeOK
  · apply preOk; decide +kernel
  apply builtinOK
  · simp [text,units,T.ok]
  · decide +kernel
theorem object_20 : IsObj shadow20 := by
  unfold shadow20
  apply nativeOK
  · apply preOk; decide +kernel
  apply builtinOK
  · simp [text,units,T.ok]
  · decide +kernel
theorem object_21 : IsObj shadow21 := by
  unfold shadow21
  apply nativeOK
  · apply preOk; decide +kernel
  apply builtinOK
  · simp [text,units,T.ok]
  · decide +kernel
theorem object_22 : IsObj shadow22 := by
  unfold shadow22
  apply nativeOK
  · apply preOk; decide +kernel
  apply builtinOK
  · simp [text,units,T.ok]
  · decide +kernel
theorem object_23 : IsObj shadow23 := by
  unfold shadow23
  apply nativeOK
  · apply preOk; decide +kernel
  apply builtinOK
  · simp [text,units,T.ok]
  · decide +kernel
theorem object_24 : IsObj shadow24 := by
  unfold shadow24
  apply nativeOK
  · apply preOk; decide +kernel
  apply builtinOK
  · simp [text,units,T.ok]
  · decide +kernel
theorem object_25 : IsObj shadow25 := by
  unfold shadow25
  apply nativeOK
  · apply preOk; decide +kernel
  apply builtinOK
  · simp [text,units,T.ok]
  · decide +kernel
theorem object_26 : IsObj shadow26 := by
  unfold shadow26
  apply nativeOK
  · apply preOk; decide +kernel
  apply builtinOK
  · simp [text,units,T.ok]
  · decide +kernel
theorem object_27 : IsObj shadow27 := by
  unfold shadow27
  apply nativeOK
  · apply preOk; decide +kernel
  apply builtinOK
  · simp [text,units,T.ok]
  · decide +kernel
theorem object_28 : IsObj shadow28 := by
  unfold shadow28
  apply nativeOK
  · apply preOk; decide +kernel
  apply builtinOK
  · simp [text,units,T.ok]
  · decide +kernel
theorem object_29 : IsObj shadow29 := by
  unfold shadow29
  apply nativeOK
  · apply preOk; decide +kernel
  apply builtinOK
  · simp [text,units,T.ok]
  · decide +kernel
theorem object_30 : IsObj shadow30 := by
  unfold shadow30
  apply nativeOK
  · apply preOk; decide +kernel
  apply builtinOK
  · simp [text,units,T.ok]
  · decide +kernel
theorem object_31 : IsObj shadow31 := by
  unfold shadow31
  apply nativeOK
  · apply preOk; decide +kernel
  apply builtinOK
  · simp [text,units,T.ok]
  · decide +kernel
theorem object_32 : IsObj shadow32 := by
  unfold shadow32
  apply nativeOK
  · apply preOk; decide +kernel
  apply builtinOK
  · simp [text,units,T.ok]
  · decide +kernel
theorem object_33 : IsObj shadow33 := by
  unfold shadow33
  apply nativeOK
  · apply preOk; decide +kernel
  apply builtinOK
  · simp [text,units,T.ok]
  · decide +kernel
theorem object_34 : IsObj shadow34 := by
  unfold shadow34
  apply nativeOK
  · apply preOk; decide +kernel
  apply builtinOK
  · simp [text,units,T.ok]
  · decide +kernel
theorem object_35 : IsObj shadow35 := by
  unfold shadow35
  apply nativeOK
  · apply preOk; decide +kernel
  apply builtinOK
  · simp [text,units,T.ok]
  · decide +kernel
theorem object_36 : IsObj shadow36 := by
  unfold shadow36
  apply nativeOK
  · apply preOk; decide +kernel
  apply builtinOK
  · simp [text,units,T.ok]
  · decide +kernel
theorem object_37 : IsObj shadow37 := by
  unfold shadow37
  apply nativeOK
  · apply preOk; decide +kernel
  apply builtinOK
  · simp [text,units,T.ok]
  · decide +kernel
theorem object_38 : IsObj shadow38 := by
  unfold shadow38
  apply nativeOK
  · apply preOk; decide +kernel
  apply builtinOK
  · simp [text,units,T.ok]
  · decide +kernel
theorem object_39 : IsObj shadow39 := by
  unfold shadow39
  apply nativeOK
  · apply preOk; decide +kernel
  apply builtinOK
  · simp [text,units,T.ok]
  · decide +kernel
theorem object_40 : IsObj shadow40 := by
  unfold shadow40
  apply nativeOK
  · apply preOk; decide +kernel
  apply builtinOK
  · simp [text,units,T.ok]
  · decide +kernel
theorem object_41 : IsObj shadow41 := by
  unfold shadow41
  apply nativeOK
  · apply preOk; decide +kernel
  apply builtinOK
  · simp [text,units,T.ok]
  · decide +kernel
theorem object_42 : IsObj shadow42 := by
  unfold shadow42
  apply nativeOK
  · apply preOk; decide +kernel
  apply builtinOK
  · simp [text,units,T.ok]
  · decide +kernel
theorem object_43 : IsObj shadow43 := by
  unfold shadow43
  apply builtinOK
  · simp [text,units,T.ok]
  · decide +kernel
theorem object_44 : IsObj shadow44 := by
  unfold shadow44
  apply nativeOK
  · apply preOk; decide +kernel
  apply builtinOK
  · simp [text,units,T.ok]
  · decide +kernel
theorem object_45 : IsObj shadow45 := by
  unfold shadow45
  apply builtinOK
  · simp [text,units,T.ok]
  · decide +kernel
theorem object_46 : IsObj shadow46 := by
  unfold shadow46
  apply nativeOK
  · apply preOk; decide +kernel
  apply builtinOK
  · simp [text,units,T.ok]
  · decide +kernel
theorem object_47 : IsObj shadow47 := by
  unfold shadow47
  apply IsObj.slotSet
  case hv => simp [present,no,flag,T.ok]
  apply builtinOK
  · simp [text,units,T.ok]
  · decide +kernel
theorem object_48 : IsObj shadow48 := by
  unfold shadow48
  apply nativeOK
  · apply preOk; decide +kernel
  apply builtinOK
  · simp [text,units,T.ok]
  · decide +kernel
theorem object_49 : IsObj shadow49 := by
  unfold shadow49
  apply IsObj.slotSet
  case hv => simp [present,num,T.ok]
  apply builtinOK
  · simp [text,units,T.ok]
  · decide +kernel
theorem object_50 : IsObj shadow50 := by
  unfold shadow50
  apply nativeOK
  · apply preOk; decide +kernel
  apply builtinOK
  · simp [text,units,T.ok]
  · decide +kernel
theorem object_51 : IsObj shadow51 := by
  unfold shadow51
  apply nativeOK
  · apply preOk; decide +kernel
  apply builtinOK
  · simp [text,units,T.ok]
  · decide +kernel
theorem object_52 : IsObj shadow52 := by
  unfold shadow52
  apply nativeOK
  · apply preOk; decide +kernel
  apply builtinOK
  · simp [text,units,T.ok]
  · decide +kernel
theorem object_53 : IsObj shadow53 := by
  unfold shadow53
  apply builtinOK
  · simp [text,units,T.ok]
  · decide +kernel
theorem object_54 : IsObj shadow54 := by
  unfold shadow54
  apply nativeOK
  · apply preOk; decide +kernel
  apply builtinOK
  · simp [text,units,T.ok]
  · decide +kernel
theorem object_55 : IsObj shadow55 := by
  unfold shadow55
  apply IsObj.slotSet
  case hv => simp [present,text,units,T.ok]
  apply builtinOK
  · simp [text,units,T.ok]
  · decide +kernel
theorem object_56 : IsObj shadow56 := by
  unfold shadow56
  apply builtinOK
  · simp [text,units,T.ok]
  · decide +kernel
theorem object_57 : IsObj shadow57 := by
  unfold shadow57
  apply nativeOK
  · apply preOk; decide +kernel
  apply builtinOK
  · simp [text,units,T.ok]
  · decide +kernel
theorem object_58 : IsObj shadow58 := by
  unfold shadow58
  apply nativeOK
  · apply preOk; decide +kernel
  apply builtinOK
  · simp [text,units,T.ok]
  · decide +kernel
theorem object_59 : IsObj shadow59 := by
  unfold shadow59
  apply builtinOK
  · simp [text,units,T.ok]
  · decide +kernel
theorem object_60 : IsObj shadow60 := by
  unfold shadow60
  apply builtinOK
  · simp [text,units,T.ok]
  · decide +kernel
theorem object_61 : IsObj shadow61 := by
  unfold shadow61
  apply builtinOK
  · simp [text,units,T.ok]
  · decide +kernel
theorem object_62 : IsObj shadow62 := by
  unfold shadow62
  apply builtinOK
  · simp [text,units,T.ok]
  · decide +kernel
theorem object_63 : IsObj shadow63 := by
  unfold shadow63
  apply builtinOK
  · simp [text,units,T.ok]
  · decide +kernel
theorem object_64 : IsObj shadow64 := by
  unfold shadow64
  apply builtinOK
  · simp [text,units,T.ok]
  · decide +kernel
theorem object_65 : IsObj shadow65 := by
  unfold shadow65
  apply builtinOK
  · simp [text,units,T.ok]
  · decide +kernel
theorem object_66 : IsObj shadow66 := by
  unfold shadow66
  apply nativeOK
  · apply preOk; decide +kernel
  apply builtinOK
  · simp [text,units,T.ok]
  · decide +kernel
theorem object_67 : IsObj shadow67 := by
  unfold shadow67
  apply nativeOK
  · apply preOk; decide +kernel
  apply builtinOK
  · simp [text,units,T.ok]
  · decide +kernel
theorem object_68 : IsObj shadow68 := by
  unfold shadow68
  apply nativeOK
  · apply preOk; decide +kernel
  apply builtinOK
  · simp [text,units,T.ok]
  · decide +kernel
theorem object_69 : IsObj shadow69 := by
  unfold shadow69
  apply nativeOK
  · apply preOk; decide +kernel
  apply builtinOK
  · simp [text,units,T.ok]
  · decide +kernel
theorem object_70 : IsObj shadow70 := by
  unfold shadow70
  apply nativeOK
  · apply preOk; decide +kernel
  apply builtinOK
  · simp [text,units,T.ok]
  · decide +kernel
theorem object_71 : IsObj shadow71 := by
  unfold shadow71
  apply nativeOK
  · apply preOk; decide +kernel
  apply builtinOK
  · simp [text,units,T.ok]
  · decide +kernel
theorem object_72 : IsObj shadow72 := by
  unfold shadow72
  apply nativeOK
  · apply preOk; decide +kernel
  apply builtinOK
  · simp [text,units,T.ok]
  · decide +kernel
theorem object_73 : IsObj shadow73 := by
  unfold shadow73
  apply builtinOK
  · simp [text,units,T.ok]
  · decide +kernel
theorem initial_ok : initial.ok = true := by
  have hg : (pre "prealloc_global").ok = true := preOk _ (by decide +kernel)
  have hi : shadowObjects.all T.ok = true := by
    simp only [shadowObjects,shadowObjects0,shadowObjects26,shadowObjects52,List.all_append,List.all_cons,List.all_nil,Bool.and_eq_true, and_true]
    repeat' apply And.intro
    · simp only [pair,T.ok,List.all_cons,List.all_nil,preOk "prealloc_throw_type_error" (by decide +kernel),object_0.clean,Bool.and_true]
    · simp only [pair,T.ok,List.all_cons,List.all_nil,preOk "prealloc_global_eval" (by decide +kernel),object_1.clean,Bool.and_true]
    · simp only [pair,T.ok,List.all_cons,List.all_nil,preOk "prealloc_global_parse_int" (by decide +kernel),object_2.clean,Bool.and_true]
    · simp only [pair,T.ok,List.all_cons,List.all_nil,preOk "prealloc_global_parse_float" (by decide +kernel),object_3.clean,Bool.and_true]
    · simp only [pair,T.ok,List.all_cons,List.all_nil,preOk "prealloc_global_is_nan" (by decide +kernel),object_4.clean,Bool.and_true]
    · simp only [pair,T.ok,List.all_cons,List.all_nil,preOk "prealloc_global_is_finite" (by decide +kernel),object_5.clean,Bool.and_true]
    · simp only [pair,T.ok,List.all_cons,List.all_nil,preOk "prealloc_global_decode_uri" (by decide +kernel),object_6.clean,Bool.and_true]
    · simp only [pair,T.ok,List.all_cons,List.all_nil,preOk "prealloc_global_decode_uri_component" (by decide +kernel),object_7.clean,Bool.and_true]
    · simp only [pair,T.ok,List.all_cons,List.all_nil,preOk "prealloc_global_encode_uri" (by decide +kernel),object_8.clean,Bool.and_true]
    · simp only [pair,T.ok,List.all_cons,List.all_nil,preOk "prealloc_global_encode_uri_component" (by decide +kernel),object_9.clean,Bool.and_true]
    · simp only [pair,T.ok,List.all_cons,List.all_nil,preOk "prealloc_object_get_proto_of" (by decide +kernel),object_10.clean,Bool.and_true]
    · simp only [pair,T.ok,List.all_cons,List.all_nil,preOk "prealloc_object_get_own_prop_descriptor" (by decide +kernel),object_11.clean,Bool.and_true]
    · simp only [pair,T.ok,List.all_cons,List.all_nil,preOk "prealloc_object_get_own_prop_name" (by decide +kernel),object_12.clean,Bool.and_true]
    · simp only [pair,T.ok,List.all_cons,List.all_nil,preOk "prealloc_object_create" (by decide +kernel),object_13.clean,Bool.and_true]
    · simp only [pair,T.ok,List.all_cons,List.all_nil,preOk "prealloc_object_define_prop" (by decide +kernel),object_14.clean,Bool.and_true]
    · simp only [pair,T.ok,List.all_cons,List.all_nil,preOk "prealloc_object_define_props" (by decide +kernel),object_15.clean,Bool.and_true]
    · simp only [pair,T.ok,List.all_cons,List.all_nil,preOk "prealloc_object_seal" (by decide +kernel),object_16.clean,Bool.and_true]
    · simp only [pair,T.ok,List.all_cons,List.all_nil,preOk "prealloc_object_freeze" (by decide +kernel),object_17.clean,Bool.and_true]
    · simp only [pair,T.ok,List.all_cons,List.all_nil,preOk "prealloc_object_prevent_extensions" (by decide +kernel),object_18.clean,Bool.and_true]
    · simp only [pair,T.ok,List.all_cons,List.all_nil,preOk "prealloc_object_is_sealed" (by decide +kernel),object_19.clean,Bool.and_true]
    · simp only [pair,T.ok,List.all_cons,List.all_nil,preOk "prealloc_object_is_frozen" (by decide +kernel),object_20.clean,Bool.and_true]
    · simp only [pair,T.ok,List.all_cons,List.all_nil,preOk "prealloc_object_is_extensible" (by decide +kernel),object_21.clean,Bool.and_true]
    · simp only [pair,T.ok,List.all_cons,List.all_nil,preOk "prealloc_object_proto_to_string" (by decide +kernel),object_22.clean,Bool.and_true]
    · simp only [pair,T.ok,List.all_cons,List.all_nil,preOk "prealloc_object_proto_value_of" (by decide +kernel),object_23.clean,Bool.and_true]
    · simp only [pair,T.ok,List.all_cons,List.all_nil,preOk "prealloc_object_proto_has_own_prop" (by decide +kernel),object_24.clean,Bool.and_true]
    · simp only [pair,T.ok,List.all_cons,List.all_nil,preOk "prealloc_object_proto_is_prototype_of" (by decide +kernel),object_25.clean,Bool.and_true]
    · simp only [pair,T.ok,List.all_cons,List.all_nil,preOk "prealloc_object_proto_prop_is_enumerable" (by decide +kernel),object_26.clean,Bool.and_true]
    · simp only [pair,T.ok,List.all_cons,List.all_nil,preOk "prealloc_function_proto_to_string" (by decide +kernel),object_27.clean,Bool.and_true]
    · simp only [pair,T.ok,List.all_cons,List.all_nil,preOk "prealloc_function_proto_call" (by decide +kernel),object_28.clean,Bool.and_true]
    · simp only [pair,T.ok,List.all_cons,List.all_nil,preOk "prealloc_function_proto_bind" (by decide +kernel),object_29.clean,Bool.and_true]
    · simp only [pair,T.ok,List.all_cons,List.all_nil,preOk "prealloc_function_proto_apply" (by decide +kernel),object_30.clean,Bool.and_true]
    · simp only [pair,T.ok,List.all_cons,List.all_nil,preOk "prealloc_array_is_array" (by decide +kernel),object_31.clean,Bool.and_true]
    · simp only [pair,T.ok,List.all_cons,List.all_nil,preOk "prealloc_array_proto_to_string" (by decide +kernel),object_32.clean,Bool.and_true]
    · simp only [pair,T.ok,List.all_cons,List.all_nil,preOk "prealloc_array_proto_join" (by decide +kernel),object_33.clean,Bool.and_true]
    · simp only [pair,T.ok,List.all_cons,List.all_nil,preOk "prealloc_array_proto_pop" (by decide +kernel),object_34.clean,Bool.and_true]
    · simp only [pair,T.ok,List.all_cons,List.all_nil,preOk "prealloc_array_proto_push" (by decide +kernel),object_35.clean,Bool.and_true]
    · simp only [pair,T.ok,List.all_cons,List.all_nil,preOk "prealloc_string_proto_to_string" (by decide +kernel),object_36.clean,Bool.and_true]
    · simp only [pair,T.ok,List.all_cons,List.all_nil,preOk "prealloc_string_proto_value_of" (by decide +kernel),object_37.clean,Bool.and_true]
    · simp only [pair,T.ok,List.all_cons,List.all_nil,preOk "prealloc_bool_proto_to_string" (by decide +kernel),object_38.clean,Bool.and_true]
    · simp only [pair,T.ok,List.all_cons,List.all_nil,preOk "prealloc_bool_proto_value_of" (by decide +kernel),object_39.clean,Bool.and_true]
    · simp only [pair,T.ok,List.all_cons,List.all_nil,preOk "prealloc_number_proto_to_string" (by decide +kernel),object_40.clean,Bool.and_true]
    · simp only [pair,T.ok,List.all_cons,List.all_nil,preOk "prealloc_number_proto_value_of" (by decide +kernel),object_41.clean,Bool.and_true]
    · simp only [pair,T.ok,List.all_cons,List.all_nil,preOk "prealloc_error_proto_to_string" (by decide +kernel),object_42.clean,Bool.and_true]
    · simp only [pair,T.ok,List.all_cons,List.all_nil,preOk "prealloc_global" (by decide +kernel),object_43.clean,Bool.and_true]
    · simp only [pair,T.ok,List.all_cons,List.all_nil,preOk "prealloc_object" (by decide +kernel),object_44.clean,Bool.and_true]
    · simp only [pair,T.ok,List.all_cons,List.all_nil,preOk "prealloc_object_proto" (by decide +kernel),object_45.clean,Bool.and_true]
    · simp only [pair,T.ok,List.all_cons,List.all_nil,preOk "prealloc_bool" (by decide +kernel),object_46.clean,Bool.and_true]
    · simp only [pair,T.ok,List.all_cons,List.all_nil,preOk "prealloc_bool_proto" (by decide +kernel),object_47.clean,Bool.and_true]
    · simp only [pair,T.ok,List.all_cons,List.all_nil,preOk "prealloc_number" (by decide +kernel),object_48.clean,Bool.and_true]
    · simp only [pair,T.ok,List.all_cons,List.all_nil,preOk "prealloc_number_proto" (by decide +kernel),object_49.clean,Bool.and_true]
    · simp only [pair,T.ok,List.all_cons,List.all_nil,preOk "prealloc_function" (by decide +kernel),object_50.clean,Bool.and_true]
    · simp only [pair,T.ok,List.all_cons,List.all_nil,preOk "prealloc_function_proto" (by decide +kernel),object_51.clean,Bool.and_true]
    · simp only [pair,T.ok,List.all_cons,List.all_nil,preOk "prealloc_array" (by decide +kernel),object_52.clean,Bool.and_true]
    · simp only [pair,T.ok,List.all_cons,List.all_nil,preOk "prealloc_array_proto" (by decide +kernel),object_53.clean,Bool.and_true]
    · simp only [pair,T.ok,List.all_cons,List.all_nil,preOk "prealloc_string" (by decide +kernel),object_54.clean,Bool.and_true]
    · simp only [pair,T.ok,List.all_cons,List.all_nil,preOk "prealloc_string_proto" (by decide +kernel),object_55.clean,Bool.and_true]
    · simp only [pair,T.ok,List.all_cons,List.all_nil,preOk "prealloc_math" (by decide +kernel),object_56.clean,Bool.and_true]
    · simp only [pair,T.ok,List.all_cons,List.all_nil,preOk "prealloc_date" (by decide +kernel),object_57.clean,Bool.and_true]
    · simp only [pair,T.ok,List.all_cons,List.all_nil,preOk "prealloc_regexp" (by decide +kernel),object_58.clean,Bool.and_true]
    · simp only [pair,T.ok,List.all_cons,List.all_nil,preOk "prealloc_error_proto" (by decide +kernel),object_59.clean,Bool.and_true]
    · simp only [pair,T.ok,List.all_cons,List.all_nil,preOk "prealloc_native_error_proto_eval" (by decide +kernel),object_60.clean,Bool.and_true]
    · simp only [pair,T.ok,List.all_cons,List.all_nil,preOk "prealloc_native_error_proto_range" (by decide +kernel),object_61.clean,Bool.and_true]
    · simp only [pair,T.ok,List.all_cons,List.all_nil,preOk "prealloc_native_error_proto_ref" (by decide +kernel),object_62.clean,Bool.and_true]
    · simp only [pair,T.ok,List.all_cons,List.all_nil,preOk "prealloc_native_error_proto_syntax" (by decide +kernel),object_63.clean,Bool.and_true]
    · simp only [pair,T.ok,List.all_cons,List.all_nil,preOk "prealloc_native_error_proto_type" (by decide +kernel),object_64.clean,Bool.and_true]
    · simp only [pair,T.ok,List.all_cons,List.all_nil,preOk "prealloc_native_error_proto_uri" (by decide +kernel),object_65.clean,Bool.and_true]
    · simp only [pair,T.ok,List.all_cons,List.all_nil,preOk "prealloc_error" (by decide +kernel),object_66.clean,Bool.and_true]
    · simp only [pair,T.ok,List.all_cons,List.all_nil,preOk "prealloc_native_error_eval" (by decide +kernel),object_67.clean,Bool.and_true]
    · simp only [pair,T.ok,List.all_cons,List.all_nil,preOk "prealloc_native_error_range" (by decide +kernel),object_68.clean,Bool.and_true]
    · simp only [pair,T.ok,List.all_cons,List.all_nil,preOk "prealloc_native_error_ref" (by decide +kernel),object_69.clean,Bool.and_true]
    · simp only [pair,T.ok,List.all_cons,List.all_nil,preOk "prealloc_native_error_syntax" (by decide +kernel),object_70.clean,Bool.and_true]
    · simp only [pair,T.ok,List.all_cons,List.all_nil,preOk "prealloc_native_error_type" (by decide +kernel),object_71.clean,Bool.and_true]
    · simp only [pair,T.ok,List.all_cons,List.all_nil,preOk "prealloc_native_error_uri" (by decide +kernel),object_72.clean,Bool.and_true]
    · simp only [pair,T.ok,List.all_cons,List.all_nil,preOk "prealloc_json" (by decide +kernel),object_73.clean,Bool.and_true]
  have he : initialObjects = shadowObjects := by rfl
  simp only [initial,he,ls,T.ok,List.all_cons,List.all_nil,hi,pair,globalEnv,envObj,hg,no,flag,Bool.and_true]
end JsProof.JSCert.Typed.Total

