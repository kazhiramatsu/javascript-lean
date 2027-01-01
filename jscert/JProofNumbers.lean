import JRoute0
import JRoute1
import JRoute2
import JRoute3
import JRoute4
import JRoute5
import JValid
import JSyntaxProof
namespace JsProof.JSCert.Typed.Total
open Concrete
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
open Values Objects
theorem total_abs_1 (x0 : E .t_int) (h0 : x0.val.ok = true) (u0 : Int) (e0 : x0.val = .z u0) : Safe (@F.abs_1 x0) := by
  apply safe
  apply calcOp (k:="abs") (xs:=[x0.val]) r80 (by simp [h0])
  rw [e0]
  change (T.z _).ok = true
  simp [T.ok]
theorem total_JsNumber_modulo_32_1 (x0 : E .t_int) (h0 : x0.val.ok = true) (u0 : Int) (e0 : x0.val = .z u0) : Safe (@F.JsNumber_modulo_32_1 x0) := by
  apply safe
  apply calcOp (k:="JsNumber.modulo_32") (xs:=[x0.val]) r58 (by simp [h0])
  rw [e0]
  change (T.z _).ok = true
  simp [T.ok]
theorem total_JsNumber_int32_bitwise_not_1 (x0 : E .t_int) (h0 : x0.val.ok = true) (u0 : Int) (e0 : x0.val = .z u0) : Safe (@F.JsNumber_int32_bitwise_not_1 x0) := by
  apply safe
  apply calcOp (k:="JsNumber.int32_bitwise_not") (xs:=[x0.val]) r57 (by simp [h0])
  rw [e0]
  change (T.z _).ok = true
  simp [T.ok]
theorem total_sym40 (x0 : E .t_int) (x1 : E .t_int) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (u0 : Int) (e0 : x0.val = .z u0) (u1 : Int) (e1 : x1.val = .z u1) : Safe (@F.sym40 x0 x1) := by
  apply safe
  apply calcOp (k:="+") (xs:=[x0.val, x1.val]) r40 (by simp [h0, h1])
  rw [e0, e1]
  change (T.z _).ok = true
  simp [T.ok]
theorem total_sym43 (x0 : E .t_int) (x1 : E .t_int) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (u0 : Int) (e0 : x0.val = .z u0) (u1 : Int) (e1 : x1.val = .z u1) : Safe (@F.sym43 x0 x1) := by
  apply safe
  apply calcOp (k:="-") (xs:=[x0.val, x1.val]) r43 (by simp [h0, h1])
  rw [e0, e1]
  change (T.z _).ok = true
  simp [T.ok]
theorem total_sym44 : Safe (@F.sym44) := by
  apply safe
  apply calcOp (k:="0") (xs:=[]) r44 (rfl)
  change (T.z _).ok = true
  simp [T.ok]
theorem total_sym45 : Safe (@F.sym45) := by
  apply safe
  apply calcOp (k:="1") (xs:=[]) r45 (rfl)
  change (T.z _).ok = true
  simp [T.ok]
theorem total_sym46 : Safe (@F.sym46) := by
  apply safe
  apply calcOp (k:="4294967295") (xs:=[]) r46 (rfl)
  change (T.z _).ok = true
  simp [T.ok]
theorem total_sym48 (x0 : E .t_int) (x1 : E .t_int) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (u0 : Int) (e0 : x0.val = .z u0) (u1 : Int) (e1 : x1.val = .z u1) : Safe (@F.sym48 x0 x1) := by
  apply safe
  apply calcOp (k:="<") (xs:=[x0.val, x1.val]) r48 (by simp [h0, h1])
  rw [e0, e1]
  change (T.val _).ok = true
  simp [T.ok]
theorem total_sym49 (x0 : E .t_int) (x1 : E .t_int) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (u0 : Int) (e0 : x0.val = .z u0) (u1 : Int) (e1 : x1.val = .z u1) : Safe (@F.sym49 x0 x1) := by
  apply safe
  apply calcOp (k:="<=") (xs:=[x0.val, x1.val]) r49 (by simp [h0, h1])
  rw [e0, e1]
  change (T.val _).ok = true
  simp [T.ok]
theorem total_sym50 (x0 : E .t_int) (x1 : E .t_int) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (u0 : Int) (e0 : x0.val = .z u0) (u1 : Int) (e1 : x1.val = .z u1) : Safe (@F.sym50 x0 x1) := by
  apply safe
  apply calcOp (k:=">") (xs:=[x0.val, x1.val]) r50 (by simp [h0, h1])
  rw [e0, e1]
  change (T.val _).ok = true
  simp [T.ok]
theorem total_sym51 (x0 : E .t_int) (x1 : E .t_int) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (u0 : Int) (e0 : x0.val = .z u0) (u1 : Int) (e1 : x1.val = .z u1) : Safe (@F.sym51 x0 x1) := by
  apply safe
  apply calcOp (k:=">=") (xs:=[x0.val, x1.val]) r51 (by simp [h0, h1])
  rw [e0, e1]
  change (T.val _).ok = true
  simp [T.ok]
theorem total_JsNumber_infinity_0 : Safe (@F.JsNumber_infinity_0) := by
  apply safe
  apply calcOp (k:="JsNumber.infinity") (xs:=[]) r56 (rfl)
  change (T.val _).ok = true
  simp [T.ok]
theorem total_JsNumber_nan_0 : Safe (@F.JsNumber_nan_0) := by
  apply safe
  apply calcOp (k:="JsNumber.nan") (xs:=[]) r59 (rfl)
  change (T.val _).ok = true
  simp [T.ok]
theorem total_JsNumber_neg_infinity_0 : Safe (@F.JsNumber_neg_infinity_0) := by
  apply safe
  apply calcOp (k:="JsNumber.neg_infinity") (xs:=[]) r61 (rfl)
  change (T.val _).ok = true
  simp [T.ok]
theorem total_JsNumber_zero_0 : Safe (@F.JsNumber_zero_0) := by
  apply safe
  apply calcOp (k:="JsNumber.zero") (xs:=[]) r66 (rfl)
  change (T.val _).ok = true
  simp [T.ok]
theorem total_JsNumber_neg_1 (x0 : E .t_number) (h0 : x0.val.ok = true) (u0 : Number) (e0 : x0.val = num u0) : Safe (@F.JsNumber_neg_1 x0) := by
  apply safe
  apply calcOp (k:="JsNumber.neg") (xs:=[x0.val]) r60 (by simp [h0])
  rw [e0]
  change (T.val _).ok = true
  simp [T.ok]
theorem total_convert_number_to_integer_1 (x0 : E .t_number) (h0 : x0.val.ok = true) (u0 : Number) (e0 : x0.val = num u0) : Safe (@F.convert_number_to_integer_1 x0) := by
  apply safe
  apply calcOp (k:="convert_number_to_integer") (xs:=[x0.val]) r151 (by simp [h0])
  rw [e0]
  change (T.val _).ok = true
  simp [T.ok]
theorem total_JsNumber_of_int_1 (x0 : E .t_int) (h0 : x0.val.ok = true) (u0 : Int) (e0 : x0.val = .z u0) : Safe (@F.JsNumber_of_int_1 x0) := by
  apply safe
  apply calcOp (k:="JsNumber.of_int") (xs:=[x0.val]) r62 (by simp [h0])
  rw [e0]
  change (T.val _).ok = true
  simp [T.ok]
theorem total_JsNumber_to_int32_1 (x0 : E .t_number) (h0 : x0.val.ok = true) (u0 : Number) (e0 : x0.val = num u0) : Safe (@F.JsNumber_to_int32_1 x0) := by
  apply safe
  apply calcOp (k:="JsNumber.to_int32") (xs:=[x0.val]) r63 (by simp [h0])
  rw [e0]
  change (T.z _).ok = true
  simp [T.ok]
theorem total_JsNumber_to_uint32_1 (x0 : E .t_number) (h0 : x0.val.ok = true) (u0 : Number) (e0 : x0.val = num u0) : Safe (@F.JsNumber_to_uint32_1 x0) := by
  apply safe
  apply calcOp (k:="JsNumber.to_uint32") (xs:=[x0.val]) r65 (by simp [h0])
  rw [e0]
  change (T.z _).ok = true
  simp [T.ok]
theorem total_JsNumber_to_string_1 (x0 : E .t_number) (h0 : x0.val.ok = true) (u0 : Number) (e0 : x0.val = num u0) : Safe (@F.JsNumber_to_string_1 x0) := by
  apply safe
  apply calcOp (k:="JsNumber.to_string") (xs:=[x0.val]) r64 (by simp [h0])
  rw [e0]
  exact goodString (.number u0)
theorem total_String_append_2 (x0 : E .t_string) (x1 : E .t_string) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (u0 : List Nat) (e0 : x0.val = units u0) (u1 : List Nat) (e1 : x1.val = units u1) : Safe (@F.String_append_2 x0 x1) := by
  apply safe
  apply calcOp (k:="String.append") (xs:=[x0.val, x1.val]) r71 (by simp [h0, h1])
  rw [e0, e1]
  change (T.val _).ok = true
  simp [T.ok]
theorem total_string_concat_2 (x0 : E .t_string) (x1 : E .t_string) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (u0 : List Nat) (e0 : x0.val = units u0) (u1 : List Nat) (e1 : x1.val = units u1) : Safe (@F.string_concat_2 x0 x1) := by
  apply safe
  apply calcOp (k:="string_concat") (xs:=[x0.val, x1.val]) r987 (by simp [h0, h1])
  rw [e0, e1]
  change (T.val _).ok = true
  simp [T.ok]
theorem total_String_length_1 (x0 : E .t_string) (h0 : x0.val.ok = true) (u0 : List Nat) (e0 : x0.val = units u0) : Safe (@F.String_length_1 x0) := by
  apply safe
  apply calcOp (k:="String.length") (xs:=[x0.val]) r72 (by simp [h0])
  rw [e0]
  change (T.z _).ok = true
  simp [T.ok]
theorem total_convert_bool_to_string_1 (x0 : E .t_bool) (h0 : x0.val.ok = true) (u0 : Bool) (e0 : x0.val = flag u0) : Safe (@F.convert_bool_to_string_1 x0) := by
  apply safe
  apply calcOp (k:="convert_bool_to_string") (xs:=[x0.val]) r149 (by simp [h0])
  rw [e0]
  exact goodString (.flag u0)
theorem total_convert_prim_to_number_1 (x0 : E .t_prim) (h0 : x0.val.ok = true) (u0 : Datum) (e0 : x0.val = .val (.primitive u0)) : Safe (@F.convert_prim_to_number_1 x0) := by
  apply safe
  apply calcOp (k:="convert_prim_to_number") (xs:=[x0.val]) r152 (by simp [h0])
  rw [e0]
  change (T.val _).ok = true
  simp [T.ok]
theorem total_convert_prim_to_string_1 (x0 : E .t_prim) (h0 : x0.val.ok = true) (u0 : Datum) (e0 : x0.val = .val (.primitive u0)) : Safe (@F.convert_prim_to_string_1 x0) := by
  apply safe
  apply calcOp (k:="convert_prim_to_string") (xs:=[x0.val]) r153 (by simp [h0])
  rw [e0]
  exact goodString u0
theorem total_convert_value_to_boolean_1 (x0 : E .t_value) (h0 : x0.val.ok = true) (u0 : Objects.Value) (e0 : x0.val = .val u0) (js : ∀ i, u0 ≠ .symbol i) : Safe (@F.convert_value_to_boolean_1 x0) := by
  apply safe
  apply calcOp (k:="convert_value_to_boolean") (xs:=[x0.val]) r154 (by simp [h0])
  rw [e0]
  cases u0 with
  | primitive d => change (flag d.truth).ok = true; simp [flag,T.ok]
  | object i => change yes.ok = true; simp [yes,flag,T.ok]
  | symbol i => exact False.elim (js i rfl)
theorem total_equality_test_for_same_type_3 (x0 : E .t_type) (x1 : E .t_value) (x2 : E .t_value) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) : Safe (@F.equality_test_for_same_type_3 x0 x1 x2) := by
  apply safe
  apply calcOp (k:="equality_test_for_same_type") (xs:=[x0.val, x1.val, x2.val]) r185 (by simp [h0, h1, h2])
  change (T.val _).ok = true
  simp [T.ok]
theorem total_inequality_test_primitive_2 (x0 : E .t_prim) (x1 : E .t_prim) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (u0 : Datum) (e0 : x0.val = .val (.primitive u0)) (u1 : Datum) (e1 : x1.val = .val (.primitive u1)) : Safe (@F.inequality_test_primitive_2 x0 x1) := by
  apply safe
  apply calcOp (k:="inequality_test_primitive") (xs:=[x0.val, x1.val]) r298 (by simp [h0, h1])
  rw [e0, e1]
  have hh := okComparison ((toNum u0).lessThan (toNum u1))
  cases u0 <;> cases u1 <;> first | (change (flag _).ok = true; simp [flag,T.ok]) | exact hh
theorem total_strict_equality_test_2 (x0 : E .t_value) (x1 : E .t_value) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) : Safe (@F.strict_equality_test_2 x0 x1) := by
  apply safe
  apply calcOp (k:="strict_equality_test") (xs:=[x0.val, x1.val]) r984 (by simp [h0, h1])
  change (T.val _).ok = true
  simp [T.ok]
theorem total_string_sub_3 (x0 : E .t_string) (x1 : E .t_int) (x2 : E .t_int) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (u0 : List Nat) (e0 : x0.val = units u0) (u1 : Int) (e1 : x1.val = .z u1) (u2 : Int) (e2 : x2.val = .z u2) : Safe (@F.string_sub_3 x0 x1 x2) := by
  apply safe
  apply calcOp (k:="string_sub") (xs:=[x0.val, x1.val, x2.val]) r989 (by simp [h0, h1, h2])
  rw [e0, e1, e2]
  change (T.val _).ok = true
  simp [T.ok]
theorem total_type_of_1 (x0 : E .t_value) (h0 : x0.val.ok = true) : Safe (@F.type_of_1 x0) := by
  apply safe
  apply calcOp (k:="type_of") (xs:=[x0.val]) r1001 (by simp [h0])
  exact goodAtom _
theorem total_alt3 (x0 : E .t_string) (x1 : E .t_string) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (u0 : List Nat) (e0 : x0.val = units u0) (u1 : List Nat) (e1 : x1.val = units u1) : Safe (@F.alt3 x0 x1) := by
  apply safe
  apply calcOp (k:="++") (xs:=[x0.val, x1.val]) r41 (by simp [h0, h1])
  rw [e0, e1]
  change (T.val _).ok = true
  simp [T.ok]
end JsProof.JSCert.Typed.Total
