import JStore
namespace JsProof.JSCert.Concrete
open Objects Values
set_option maxHeartbeats 5000000

private def preNames0 : List (String) := [
  "prealloc_array",
  "prealloc_array_is_array",
  "prealloc_array_proto",
  "prealloc_array_proto_join",
  "prealloc_array_proto_pop",
  "prealloc_array_proto_push",
  "prealloc_array_proto_to_string",
  "prealloc_bool",
  "prealloc_bool_proto",
  "prealloc_bool_proto_to_string",
  "prealloc_bool_proto_value_of",
  "prealloc_date",
  "prealloc_error",
  "prealloc_error_proto",
  "prealloc_error_proto_to_string",
  "prealloc_function",
  "prealloc_function_proto",
  "prealloc_function_proto_apply",
  "prealloc_function_proto_bind",
  "prealloc_function_proto_call",
  "prealloc_function_proto_to_string",
  "prealloc_global",
  "prealloc_global_decode_uri",
  "prealloc_global_decode_uri_component",
  "prealloc_global_encode_uri",
  "prealloc_global_encode_uri_component"]
private def preNames26 : List (String) := [
  "prealloc_global_eval",
  "prealloc_global_is_finite",
  "prealloc_global_is_nan",
  "prealloc_global_parse_float",
  "prealloc_global_parse_int",
  "prealloc_json",
  "prealloc_math",
  "prealloc_native_error_eval",
  "prealloc_native_error_proto_eval",
  "prealloc_native_error_proto_range",
  "prealloc_native_error_proto_ref",
  "prealloc_native_error_proto_syntax",
  "prealloc_native_error_proto_type",
  "prealloc_native_error_proto_uri",
  "prealloc_native_error_range",
  "prealloc_native_error_ref",
  "prealloc_native_error_syntax",
  "prealloc_native_error_type",
  "prealloc_native_error_uri",
  "prealloc_number",
  "prealloc_number_proto",
  "prealloc_number_proto_to_string",
  "prealloc_number_proto_value_of",
  "prealloc_object",
  "prealloc_object_create",
  "prealloc_object_define_prop"]
private def preNames52 : List (String) := [
  "prealloc_object_define_props",
  "prealloc_object_freeze",
  "prealloc_object_get_own_prop_descriptor",
  "prealloc_object_get_own_prop_name",
  "prealloc_object_get_proto_of",
  "prealloc_object_is_extensible",
  "prealloc_object_is_frozen",
  "prealloc_object_is_sealed",
  "prealloc_object_prevent_extensions",
  "prealloc_object_proto",
  "prealloc_object_proto_has_own_prop",
  "prealloc_object_proto_is_prototype_of",
  "prealloc_object_proto_prop_is_enumerable",
  "prealloc_object_proto_to_string",
  "prealloc_object_proto_value_of",
  "prealloc_object_seal",
  "prealloc_regexp",
  "prealloc_string",
  "prealloc_string_proto",
  "prealloc_string_proto_to_string",
  "prealloc_string_proto_value_of",
  "prealloc_throw_type_error"]
def preNames := preNames0 ++ preNames26 ++ preNames52
def pre (name : String) : T :=
  let i := preNames.idxOf name
  if i < preNames.length then loc i else .fault name
def builtin (proto cls : T) (props : List (String × T × Bool)) :=
  props.foldl (fun o (k,v,b) =>
    match text k,v with
    | .val (.primitive (.text u)),.val x => modify o (fun a => a.put (.string u) (.data x b false b))
    | _,_ => T.fault k) (newObject proto cls)
def nativeFn (l : T) (ctor : Bool) (o : T) :=
  setSlots o [("object_call_",present (.node "call_prealloc" [l])),
    ("object_construct_",if ctor then present (.node "construct_prealloc" [l]) else absent),
    ("object_has_instance_",if ctor then present (atom "builtin_has_instance_function") else absent)]

private def initial0 := modify (setSlots (nativeFn (pre "prealloc_throw_type_error") false (builtin (pre "prealloc_function_proto") (text "Function") [("length", num (.ofNat 0), false)])) [("object_scope_",present rootLex),("object_formal_parameters_",present nilV)]) (fun a => {a with extensible := false})
private def initial1 := nativeFn (pre "prealloc_global_eval") false (builtin (pre "prealloc_function_proto") (text "Function") [("length", num (.ofNat 1), false)])
private def initial2 := nativeFn (pre "prealloc_global_parse_int") false (builtin (pre "prealloc_function_proto") (text "Function") [("length", num (.ofNat 2), false)])
private def initial3 := nativeFn (pre "prealloc_global_parse_float") false (builtin (pre "prealloc_function_proto") (text "Function") [("length", num (.ofNat 1), false)])
private def initial4 := nativeFn (pre "prealloc_global_is_nan") false (builtin (pre "prealloc_function_proto") (text "Function") [("length", num (.ofNat 1), false)])
private def initial5 := nativeFn (pre "prealloc_global_is_finite") false (builtin (pre "prealloc_function_proto") (text "Function") [("length", num (.ofNat 1), false)])
private def initial6 := nativeFn (pre "prealloc_global_decode_uri") false (builtin (pre "prealloc_function_proto") (text "Function") [("length", num (.ofNat 1), false)])
private def initial7 := nativeFn (pre "prealloc_global_decode_uri_component") false (builtin (pre "prealloc_function_proto") (text "Function") [("length", num (.ofNat 1), false)])
private def initial8 := nativeFn (pre "prealloc_global_encode_uri") false (builtin (pre "prealloc_function_proto") (text "Function") [("length", num (.ofNat 1), false)])
private def initial9 := nativeFn (pre "prealloc_global_encode_uri_component") false (builtin (pre "prealloc_function_proto") (text "Function") [("length", num (.ofNat 1), false)])
private def initial10 := nativeFn (pre "prealloc_object_get_proto_of") false (builtin (pre "prealloc_function_proto") (text "Function") [("length", num (.ofNat 1), false)])
private def initial11 := nativeFn (pre "prealloc_object_get_own_prop_descriptor") false (builtin (pre "prealloc_function_proto") (text "Function") [("length", num (.ofNat 1), false)])
private def initial12 := nativeFn (pre "prealloc_object_get_own_prop_name") false (builtin (pre "prealloc_function_proto") (text "Function") [("length", num (.ofNat 1), false)])
private def initial13 := nativeFn (pre "prealloc_object_create") false (builtin (pre "prealloc_function_proto") (text "Function") [("length", num (.ofNat 2), false)])
private def initial14 := nativeFn (pre "prealloc_object_define_prop") false (builtin (pre "prealloc_function_proto") (text "Function") [("length", num (.ofNat 3), false)])
private def initial15 := nativeFn (pre "prealloc_object_define_props") false (builtin (pre "prealloc_function_proto") (text "Function") [("length", num (.ofNat 2), false)])
private def initial16 := nativeFn (pre "prealloc_object_seal") false (builtin (pre "prealloc_function_proto") (text "Function") [("length", num (.ofNat 1), false)])
private def initial17 := nativeFn (pre "prealloc_object_freeze") false (builtin (pre "prealloc_function_proto") (text "Function") [("length", num (.ofNat 1), false)])
private def initial18 := nativeFn (pre "prealloc_object_prevent_extensions") false (builtin (pre "prealloc_function_proto") (text "Function") [("length", num (.ofNat 1), false)])
private def initial19 := nativeFn (pre "prealloc_object_is_sealed") false (builtin (pre "prealloc_function_proto") (text "Function") [("length", num (.ofNat 1), false)])
private def initial20 := nativeFn (pre "prealloc_object_is_frozen") false (builtin (pre "prealloc_function_proto") (text "Function") [("length", num (.ofNat 1), false)])
private def initial21 := nativeFn (pre "prealloc_object_is_extensible") false (builtin (pre "prealloc_function_proto") (text "Function") [("length", num (.ofNat 1), false)])
private def initial22 := nativeFn (pre "prealloc_object_proto_to_string") false (builtin (pre "prealloc_function_proto") (text "Function") [("length", num (.ofNat 0), false)])
private def initial23 := nativeFn (pre "prealloc_object_proto_value_of") false (builtin (pre "prealloc_function_proto") (text "Function") [("length", num (.ofNat 0), false)])
private def initial24 := nativeFn (pre "prealloc_object_proto_has_own_prop") false (builtin (pre "prealloc_function_proto") (text "Function") [("length", num (.ofNat 0), false)])
private def initial25 := nativeFn (pre "prealloc_object_proto_is_prototype_of") false (builtin (pre "prealloc_function_proto") (text "Function") [("length", num (.ofNat 1), false)])
private def initial26 := nativeFn (pre "prealloc_object_proto_prop_is_enumerable") false (builtin (pre "prealloc_function_proto") (text "Function") [("length", num (.ofNat 1), false)])
private def initial27 := nativeFn (pre "prealloc_function_proto_to_string") false (builtin (pre "prealloc_function_proto") (text "Function") [("length", num (.ofNat 0), false)])
private def initial28 := nativeFn (pre "prealloc_function_proto_call") false (builtin (pre "prealloc_function_proto") (text "Function") [("length", num (.ofNat 1), false)])
private def initial29 := nativeFn (pre "prealloc_function_proto_bind") false (builtin (pre "prealloc_function_proto") (text "Function") [("length", num (.ofNat 1), false)])
private def initial30 := nativeFn (pre "prealloc_function_proto_apply") false (builtin (pre "prealloc_function_proto") (text "Function") [("length", num (.ofNat 2), false)])
private def initial31 := nativeFn (pre "prealloc_array_is_array") false (builtin (pre "prealloc_function_proto") (text "Function") [("length", num (.ofNat 1), false)])
private def initial32 := nativeFn (pre "prealloc_array_proto_to_string") false (builtin (pre "prealloc_function_proto") (text "Function") [("length", num (.ofNat 0), false)])
private def initial33 := nativeFn (pre "prealloc_array_proto_join") false (builtin (pre "prealloc_function_proto") (text "Function") [("length", num (.ofNat 1), false)])
private def initial34 := nativeFn (pre "prealloc_array_proto_pop") false (builtin (pre "prealloc_function_proto") (text "Function") [("length", num (.ofNat 0), false)])
private def initial35 := nativeFn (pre "prealloc_array_proto_push") false (builtin (pre "prealloc_function_proto") (text "Function") [("length", num (.ofNat 1), false)])
private def initial36 := nativeFn (pre "prealloc_string_proto_to_string") false (builtin (pre "prealloc_function_proto") (text "Function") [("length", num (.ofNat 0), false)])
private def initial37 := nativeFn (pre "prealloc_string_proto_value_of") false (builtin (pre "prealloc_function_proto") (text "Function") [("length", num (.ofNat 0), false)])
private def initial38 := nativeFn (pre "prealloc_bool_proto_to_string") false (builtin (pre "prealloc_function_proto") (text "Function") [("length", num (.ofNat 0), false)])
private def initial39 := nativeFn (pre "prealloc_bool_proto_value_of") false (builtin (pre "prealloc_function_proto") (text "Function") [("length", num (.ofNat 0), false)])
private def initial40 := nativeFn (pre "prealloc_number_proto_to_string") false (builtin (pre "prealloc_function_proto") (text "Function") [("length", num (.ofNat 0), false)])
private def initial41 := nativeFn (pre "prealloc_number_proto_value_of") false (builtin (pre "prealloc_function_proto") (text "Function") [("length", num (.ofNat 0), false)])
private def initial42 := nativeFn (pre "prealloc_error_proto_to_string") false (builtin (pre "prealloc_function_proto") (text "Function") [("length", num (.ofNat 0), false)])
private def initial43 := builtin (pre "prealloc_object_proto") (text "Global") [("NaN", num .nan, false), ("Infinity", num .posInfinity, false), ("undefined", undef, false), ("eval", pre "prealloc_global_eval", true), ("parseInt", pre "prealloc_global_parse_int", true), ("parseFloat", pre "prealloc_global_parse_float", true), ("isNaN", pre "prealloc_global_is_nan", true), ("isFinite", pre "prealloc_global_is_finite", true), ("decodeURI", pre "prealloc_global_decode_uri", true), ("decodeURIComponent", pre "prealloc_global_decode_uri_component", true), ("encodeURI", pre "prealloc_global_encode_uri", true), ("encodeURIComponent", pre "prealloc_global_encode_uri_component", true), ("Object", pre "prealloc_object", true), ("Function", pre "prealloc_function", true), ("Array", pre "prealloc_array", true), ("String", pre "prealloc_string", true), ("Boolean", pre "prealloc_bool", true), ("Number", pre "prealloc_number", true), ("Math", pre "prealloc_math", true), ("Date", pre "prealloc_date", true), ("RegExp", pre "prealloc_regexp", true), ("Error", pre "prealloc_error", true), ("EvalError", pre "prealloc_native_error_eval", true), ("RangeError", pre "prealloc_native_error_range", true), ("ReferenceError", pre "prealloc_native_error_ref", true), ("SyntaxError", pre "prealloc_native_error_syntax", true), ("TypeError", pre "prealloc_native_error_type", true), ("URIError", pre "prealloc_native_error_uri", true), ("JSON", pre "prealloc_json", true)]
private def initial44 := nativeFn (pre "prealloc_object") true (builtin (pre "prealloc_function_proto") (text "Function") [("prototype", pre "prealloc_object_proto", false), ("getPrototypeOf", pre "prealloc_object_get_proto_of", true), ("getOwnPropertyDescriptor", pre "prealloc_object_get_own_prop_descriptor", true), ("getOwnPropertyNames", pre "prealloc_object_get_own_prop_name", true), ("create", pre "prealloc_object_create", true), ("defineProperty", pre "prealloc_object_define_prop", true), ("defineProperties", pre "prealloc_object_define_props", true), ("seal", pre "prealloc_object_seal", true), ("freeze", pre "prealloc_object_freeze", true), ("preventExtensions", pre "prealloc_object_prevent_extensions", true), ("isSealed", pre "prealloc_object_is_sealed", true), ("isFrozen", pre "prealloc_object_is_frozen", true), ("isExtensible", pre "prealloc_object_is_extensible", true), ("length", num (.ofNat 1), false)])
private def initial45 := builtin (nullV) (text "Object") [("constructor", pre "prealloc_object", true), ("toString", pre "prealloc_object_proto_to_string", true), ("valueOf", pre "prealloc_object_proto_value_of", true), ("hasOwnProperty", pre "prealloc_object_proto_has_own_prop", true), ("isPrototypeOf", pre "prealloc_object_proto_is_prototype_of", true), ("propertyIsEnumerable", pre "prealloc_object_proto_prop_is_enumerable", true)]
private def initial46 := nativeFn (pre "prealloc_bool") true (builtin (pre "prealloc_function_proto") (text "Function") [("prototype", pre "prealloc_bool_proto", false), ("length", num (.ofNat 1), false)])
private def initial47 := setSlot (builtin (pre "prealloc_object_proto") (text "Boolean") [("constructor", pre "prealloc_bool", true), ("toString", pre "prealloc_bool_proto_to_string", true), ("valueOf", pre "prealloc_bool_proto_value_of", true)]) "object_prim_value_" (present (no))
private def initial48 := nativeFn (pre "prealloc_number") true (builtin (pre "prealloc_function_proto") (text "Function") [("prototype", pre "prealloc_number_proto", false), ("NaN", num .nan, false), ("NEGATIVE_INFINITY", num .negInfinity, false), ("POSITIVE_INFINITY", num .posInfinity, false), ("MAX_VALUE", num (.ofBits 0x7fefffffffffffff), false), ("MIN_VALUE", num (.ofBits 1), false), ("length", num (.ofNat 1), false)])
private def initial49 := setSlot (builtin (pre "prealloc_object_proto") (text "Number") [("constructor", pre "prealloc_number", true), ("toString", pre "prealloc_number_proto_to_string", true), ("valueOf", pre "prealloc_number_proto_value_of", true)]) "object_prim_value_" (present (num .posZero))
private def initial50 := nativeFn (pre "prealloc_function") true (builtin (pre "prealloc_function_proto") (text "Function") [("prototype", pre "prealloc_function_proto", false), ("length", num (.ofNat 1), false)])
private def initial51 := nativeFn (pre "prealloc_function_proto") false (builtin (pre "prealloc_object_proto") (text "Function") [("constructor", pre "prealloc_function", true), ("toString", pre "prealloc_function_proto_to_string", true), ("apply", pre "prealloc_function_proto_apply", true), ("call", pre "prealloc_function_proto_call", true), ("bind", pre "prealloc_function_proto_bind", true), ("length", num .posZero, false)])
private def initial52 := nativeFn (pre "prealloc_array") true (builtin (pre "prealloc_function_proto") (text "Function") [("prototype", pre "prealloc_array_proto", false), ("isArray", pre "prealloc_array_is_array", true), ("length", num (.ofNat 1), false), ("length", num (.ofNat 1), false)])
private def initial53 := builtin (pre "prealloc_object_proto") (text "Array") [("constructor", pre "prealloc_array", true), ("toString", pre "prealloc_array_proto_to_string", true), ("join", pre "prealloc_array_proto_join", true), ("pop", pre "prealloc_array_proto_pop", true), ("push", pre "prealloc_array_proto_push", true), ("length", num (.ofNat 0), false)]
private def initial54 := nativeFn (pre "prealloc_string") true (builtin (pre "prealloc_function_proto") (text "Function") [("prototype", pre "prealloc_string_proto", false), ("length", num (.ofNat 1), false)])
private def initial55 := setSlot (builtin (pre "prealloc_object_proto") (text "String") [("constructor", pre "prealloc_string", true), ("toString", pre "prealloc_string_proto_to_string", true), ("valueOf", pre "prealloc_string_proto_value_of", true)]) "object_prim_value_" (present (text ""))
private def initial56 := builtin (pre "prealloc_object_proto") (text "Math") [("PI", num (.ofBits 0x400921fb54442d18), false), ("E", num (.ofBits 0x4005bf0a8b145769), false), ("LN2", num (.ofBits 0x3fe62e42fefa39ef), false)]
private def initial57 := nativeFn (pre "prealloc_date") true (builtin (pre "prealloc_function_proto") (text "Function") [("length", num (.ofNat 1), false)])
private def initial58 := nativeFn (pre "prealloc_regexp") true (builtin (pre "prealloc_function_proto") (text "Function") [("length", num (.ofNat 1), false)])
private def initial59 := builtin (pre "prealloc_object_proto") (text "Error") [("constructor", pre "prealloc_error", true), ("name", text "Error", true), ("message", text "", true), ("toString", pre "prealloc_error_proto_to_string", true)]
private def initial60 := builtin (pre "prealloc_error_proto") (text "Error") [("constructor", pre "prealloc_native_error_eval", true), ("name", text "EvalError", true), ("message", text "", true)]
private def initial61 := builtin (pre "prealloc_error_proto") (text "Error") [("constructor", pre "prealloc_native_error_range", true), ("name", text "RangeError", true), ("message", text "", true)]
private def initial62 := builtin (pre "prealloc_error_proto") (text "Error") [("constructor", pre "prealloc_native_error_ref", true), ("name", text "ReferenceError", true), ("message", text "", true)]
private def initial63 := builtin (pre "prealloc_error_proto") (text "Error") [("constructor", pre "prealloc_native_error_syntax", true), ("name", text "SyntaxError", true), ("message", text "", true)]
private def initial64 := builtin (pre "prealloc_error_proto") (text "Error") [("constructor", pre "prealloc_native_error_type", true), ("name", text "TypeError", true), ("message", text "", true)]
private def initial65 := builtin (pre "prealloc_error_proto") (text "Error") [("constructor", pre "prealloc_native_error_uri", true), ("name", text "URIError", true), ("message", text "", true)]
private def initial66 := nativeFn (pre "prealloc_error") true (builtin (pre "prealloc_function_proto") (text "Function") [("prototype", pre "prealloc_error_proto", false), ("length", num (.ofNat 1), false)])
private def initial67 := nativeFn (pre "prealloc_native_error_eval") true (builtin (pre "prealloc_function_proto") (text "Function") [("prototype", pre "prealloc_native_error_proto_eval", false), ("length", num (.ofNat 1), false)])
private def initial68 := nativeFn (pre "prealloc_native_error_range") true (builtin (pre "prealloc_function_proto") (text "Function") [("prototype", pre "prealloc_native_error_proto_range", false), ("length", num (.ofNat 1), false)])
private def initial69 := nativeFn (pre "prealloc_native_error_ref") true (builtin (pre "prealloc_function_proto") (text "Function") [("prototype", pre "prealloc_native_error_proto_ref", false), ("length", num (.ofNat 1), false)])
private def initial70 := nativeFn (pre "prealloc_native_error_syntax") true (builtin (pre "prealloc_function_proto") (text "Function") [("prototype", pre "prealloc_native_error_proto_syntax", false), ("length", num (.ofNat 1), false)])
private def initial71 := nativeFn (pre "prealloc_native_error_type") true (builtin (pre "prealloc_function_proto") (text "Function") [("prototype", pre "prealloc_native_error_proto_type", false), ("length", num (.ofNat 1), false)])
private def initial72 := nativeFn (pre "prealloc_native_error_uri") true (builtin (pre "prealloc_function_proto") (text "Function") [("prototype", pre "prealloc_native_error_proto_uri", false), ("length", num (.ofNat 1), false)])
private def initial73 := builtin (pre "prealloc_object_proto") (text "JSON") []
private def initialObjects0 : List (T) := [
  pair (pre "prealloc_throw_type_error") initial0,
  pair (pre "prealloc_global_eval") initial1,
  pair (pre "prealloc_global_parse_int") initial2,
  pair (pre "prealloc_global_parse_float") initial3,
  pair (pre "prealloc_global_is_nan") initial4,
  pair (pre "prealloc_global_is_finite") initial5,
  pair (pre "prealloc_global_decode_uri") initial6,
  pair (pre "prealloc_global_decode_uri_component") initial7,
  pair (pre "prealloc_global_encode_uri") initial8,
  pair (pre "prealloc_global_encode_uri_component") initial9,
  pair (pre "prealloc_object_get_proto_of") initial10,
  pair (pre "prealloc_object_get_own_prop_descriptor") initial11,
  pair (pre "prealloc_object_get_own_prop_name") initial12,
  pair (pre "prealloc_object_create") initial13,
  pair (pre "prealloc_object_define_prop") initial14,
  pair (pre "prealloc_object_define_props") initial15,
  pair (pre "prealloc_object_seal") initial16,
  pair (pre "prealloc_object_freeze") initial17,
  pair (pre "prealloc_object_prevent_extensions") initial18,
  pair (pre "prealloc_object_is_sealed") initial19,
  pair (pre "prealloc_object_is_frozen") initial20,
  pair (pre "prealloc_object_is_extensible") initial21,
  pair (pre "prealloc_object_proto_to_string") initial22,
  pair (pre "prealloc_object_proto_value_of") initial23,
  pair (pre "prealloc_object_proto_has_own_prop") initial24,
  pair (pre "prealloc_object_proto_is_prototype_of") initial25]
private def initialObjects26 : List (T) := [
  pair (pre "prealloc_object_proto_prop_is_enumerable") initial26,
  pair (pre "prealloc_function_proto_to_string") initial27,
  pair (pre "prealloc_function_proto_call") initial28,
  pair (pre "prealloc_function_proto_bind") initial29,
  pair (pre "prealloc_function_proto_apply") initial30,
  pair (pre "prealloc_array_is_array") initial31,
  pair (pre "prealloc_array_proto_to_string") initial32,
  pair (pre "prealloc_array_proto_join") initial33,
  pair (pre "prealloc_array_proto_pop") initial34,
  pair (pre "prealloc_array_proto_push") initial35,
  pair (pre "prealloc_string_proto_to_string") initial36,
  pair (pre "prealloc_string_proto_value_of") initial37,
  pair (pre "prealloc_bool_proto_to_string") initial38,
  pair (pre "prealloc_bool_proto_value_of") initial39,
  pair (pre "prealloc_number_proto_to_string") initial40,
  pair (pre "prealloc_number_proto_value_of") initial41,
  pair (pre "prealloc_error_proto_to_string") initial42,
  pair (pre "prealloc_global") initial43,
  pair (pre "prealloc_object") initial44,
  pair (pre "prealloc_object_proto") initial45,
  pair (pre "prealloc_bool") initial46,
  pair (pre "prealloc_bool_proto") initial47,
  pair (pre "prealloc_number") initial48,
  pair (pre "prealloc_number_proto") initial49,
  pair (pre "prealloc_function") initial50,
  pair (pre "prealloc_function_proto") initial51]
private def initialObjects52 : List (T) := [
  pair (pre "prealloc_array") initial52,
  pair (pre "prealloc_array_proto") initial53,
  pair (pre "prealloc_string") initial54,
  pair (pre "prealloc_string_proto") initial55,
  pair (pre "prealloc_math") initial56,
  pair (pre "prealloc_date") initial57,
  pair (pre "prealloc_regexp") initial58,
  pair (pre "prealloc_error_proto") initial59,
  pair (pre "prealloc_native_error_proto_eval") initial60,
  pair (pre "prealloc_native_error_proto_range") initial61,
  pair (pre "prealloc_native_error_proto_ref") initial62,
  pair (pre "prealloc_native_error_proto_syntax") initial63,
  pair (pre "prealloc_native_error_proto_type") initial64,
  pair (pre "prealloc_native_error_proto_uri") initial65,
  pair (pre "prealloc_error") initial66,
  pair (pre "prealloc_native_error_eval") initial67,
  pair (pre "prealloc_native_error_range") initial68,
  pair (pre "prealloc_native_error_ref") initial69,
  pair (pre "prealloc_native_error_syntax") initial70,
  pair (pre "prealloc_native_error_type") initial71,
  pair (pre "prealloc_native_error_uri") initial72,
  pair (pre "prealloc_json") initial73]
def initialObjects := initialObjects0 ++ initialObjects26 ++ initialObjects52
def initial := T.node "state" [ls initialObjects,ls [pair globalEnv (envObj (pre "prealloc_global") no)],.z 1]
end JsProof.JSCert.Concrete
