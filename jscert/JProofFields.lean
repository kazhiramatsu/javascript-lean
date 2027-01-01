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
theorem total_attributes_accessor_get_1 (x0 : E .t_attributes_accessor) (h0 : x0.val.ok = true) (g0 s0 : Option Nat) (b0 c0 : Bool) (e0 : x0.val = .attr (.accessor g0 s0 b0 c0)) : Safe (@F.attributes_accessor_get_1 x0) := by
  apply safe
  apply calcOp (k:="attributes_accessor_get") (xs:=[x0.val]) r87 (by simp [h0])
  rw [e0]
  exact goodAcc _
theorem total_attributes_accessor_set_1 (x0 : E .t_attributes_accessor) (h0 : x0.val.ok = true) (g0 s0 : Option Nat) (b0 c0 : Bool) (e0 : x0.val = .attr (.accessor g0 s0 b0 c0)) : Safe (@F.attributes_accessor_set_1 x0) := by
  apply safe
  apply calcOp (k:="attributes_accessor_set") (xs:=[x0.val]) r92 (by simp [h0])
  rw [e0]
  exact goodAcc _
theorem total_attributes_accessor_intro_4 (x0 : E .t_value) (x1 : E .t_value) (x2 : E .t_bool) (x3 : E .t_bool) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (h3 : x3.val.ok = true) (g s : Option Nat) (gok : x0.val.acc? = some g) (sok : x1.val.acc? = some s) : Safe (@F.attributes_accessor_intro_4 x0 x1 x2 x3) := by
  apply safe
  apply calcOp (k:="attributes_accessor_intro") (xs:=[x0.val, x1.val, x2.val, x3.val]) r88 (by simp [h0, h1, h2, h3])
  have hn : numeric "attributes_accessor_intro" [x0.val, x1.val, x2.val, x3.val] = none := by rfl
  have hd : descriptors "attributes_accessor_intro" [x0.val, x1.val, x2.val, x3.val] = some (T.attr (.accessor g s (x2.val == yes) (x3.val == yes))) := by
    change (x0.val.acc?.bind fun a => x1.val.acc?.bind fun b => some (T.attr (.accessor a b (x2.val == yes) (x3.val == yes)))) = _
    simp [gok,sok]
  unfold compute
  rw [hn,hd]
  change (T.attr _).ok = true
  simp [T.ok]
theorem total_attributes_accessor_of_attributes_data_1 (x0 : E .t_attributes_data) (h0 : x0.val.ok = true) (v0 : Objects.Value) (w0 b0 c0 : Bool) (e0 : x0.val = .attr (.data v0 w0 b0 c0)) : Safe (@F.attributes_accessor_of_attributes_data_1 x0) := by
  apply safe
  apply calcOp (k:="attributes_accessor_of_attributes_data") (xs:=[x0.val]) r90 (by simp [h0])
  rw [e0]
  change (T.attr _).ok = true
  simp [T.ok]
theorem total_attributes_accessor_of_descriptor_1 (x0 : E .t_descriptor) (h0 : x0.val.ok = true) (u0 : Objects.Properties.Fields) (e0 : x0.val = .fields u0) : Safe (@F.attributes_accessor_of_descriptor_1 x0) := by
  apply safe
  apply calcOp (k:="attributes_accessor_of_descriptor") (xs:=[x0.val]) r91 (by simp [h0])
  rw [e0]
  change (T.attr _).ok = true
  simp [T.ok]
theorem total_attributes_change_accessor_on_non_configurable_2 (x0 : E .t_attributes_accessor) (x1 : E .t_descriptor) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (g0 s0 : Option Nat) (b0 c0 : Bool) (e0 : x0.val = .attr (.accessor g0 s0 b0 c0)) (u1 : Objects.Properties.Fields) (e1 : x1.val = .fields u1) : Safe (@F.attributes_change_accessor_on_non_configurable_2 x0 x1) := by
  apply safe
  apply calcOp (k:="attributes_change_accessor_on_non_configurable") (xs:=[x0.val, x1.val]) r93 (by simp [h0, h1])
  rw [e0, e1]
  change (T.val _).ok = true
  simp [T.ok]
theorem total_attributes_change_data_on_non_configurable_2 (x0 : E .t_attributes_data) (x1 : E .t_descriptor) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (v0 : Objects.Value) (w0 b0 c0 : Bool) (e0 : x0.val = .attr (.data v0 w0 b0 c0)) (u1 : Objects.Properties.Fields) (e1 : x1.val = .fields u1) : Safe (@F.attributes_change_data_on_non_configurable_2 x0 x1) := by
  apply safe
  apply calcOp (k:="attributes_change_data_on_non_configurable") (xs:=[x0.val, x1.val]) r94 (by simp [h0, h1])
  rw [e0, e1]
  change (T.val _).ok = true
  simp [T.ok]
theorem total_attributes_change_enumerable_on_non_configurable_2 (x0 : E .t_attributes) (x1 : E .t_descriptor) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (u0 : Objects.Descriptor) (e0 : x0.val = .attr u0) (u1 : Objects.Properties.Fields) (e1 : x1.val = .fields u1) : Safe (@F.attributes_change_enumerable_on_non_configurable_2 x0 x1) := by
  apply safe
  apply calcOp (k:="attributes_change_enumerable_on_non_configurable") (xs:=[x0.val, x1.val]) r95 (by simp [h0, h1])
  rw [e0, e1]
  change (T.val _).ok = true
  simp [T.ok]
theorem total_attributes_configurable_1 (x0 : E .t_attributes) (h0 : x0.val.ok = true) (u0 : Objects.Descriptor) (e0 : x0.val = .attr u0) : Safe (@F.attributes_configurable_1 x0) := by
  apply safe
  apply calcOp (k:="attributes_configurable") (xs:=[x0.val]) r96 (by simp [h0])
  rw [e0]
  change (T.val _).ok = true
  simp [T.ok]
theorem total_attributes_enumerable_1 (x0 : E .t_attributes) (h0 : x0.val.ok = true) (u0 : Objects.Descriptor) (e0 : x0.val = .attr u0) : Safe (@F.attributes_enumerable_1 x0) := by
  apply safe
  apply calcOp (k:="attributes_enumerable") (xs:=[x0.val]) r107 (by simp [h0])
  rw [e0]
  change (T.val _).ok = true
  simp [T.ok]
theorem total_attributes_is_data_1 (x0 : E .t_attributes) (h0 : x0.val.ok = true) (u0 : Objects.Descriptor) (e0 : x0.val = .attr u0) : Safe (@F.attributes_is_data_1 x0) := by
  apply safe
  apply calcOp (k:="attributes_is_data") (xs:=[x0.val]) r108 (by simp [h0])
  rw [e0]
  change (T.val _).ok = true
  simp [T.ok]
theorem total_attributes_writable_1 (x0 : E .t_attributes) (h0 : x0.val.ok = true) (u0 : Objects.Descriptor) (e0 : x0.val = .attr u0) : Safe (@F.attributes_writable_1 x0) := by
  apply safe
  apply calcOp (k:="attributes_writable") (xs:=[x0.val]) r111 (by simp [h0])
  rw [e0]
  change (T.val _).ok = true
  simp [T.ok]
theorem total_attributes_data_intro_4 (x0 : E .t_value) (x1 : E .t_bool) (x2 : E .t_bool) (x3 : E .t_bool) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (h3 : x3.val.ok = true) (u0 : Objects.Value) (e0 : x0.val = .val u0) : Safe (@F.attributes_data_intro_4 x0 x1 x2 x3) := by
  apply safe
  apply calcOp (k:="attributes_data_intro") (xs:=[x0.val, x1.val, x2.val, x3.val]) r97 (by simp [h0, h1, h2, h3])
  rw [e0]
  change (T.attr _).ok = true
  simp [T.ok]
theorem total_attributes_data_intro_all_true_1 (x0 : E .t_value) (h0 : x0.val.ok = true) (u0 : Objects.Value) (e0 : x0.val = .val u0) : Safe (@F.attributes_data_intro_all_true_1 x0) := by
  apply safe
  apply calcOp (k:="attributes_data_intro_all_true") (xs:=[x0.val]) r98 (by simp [h0])
  rw [e0]
  change (T.attr _).ok = true
  simp [T.ok]
theorem total_attributes_data_intro_constant_1 (x0 : E .t_value) (h0 : x0.val.ok = true) (u0 : Objects.Value) (e0 : x0.val = .val u0) : Safe (@F.attributes_data_intro_constant_1 x0) := by
  apply safe
  apply calcOp (k:="attributes_data_intro_constant") (xs:=[x0.val]) r99 (by simp [h0])
  rw [e0]
  change (T.attr _).ok = true
  simp [T.ok]
theorem total_attributes_data_of_attributes_accessor_1 (x0 : E .t_attributes_accessor) (h0 : x0.val.ok = true) (g0 s0 : Option Nat) (b0 c0 : Bool) (e0 : x0.val = .attr (.accessor g0 s0 b0 c0)) : Safe (@F.attributes_data_of_attributes_accessor_1 x0) := by
  apply safe
  apply calcOp (k:="attributes_data_of_attributes_accessor") (xs:=[x0.val]) r101 (by simp [h0])
  rw [e0]
  change (T.attr _).ok = true
  simp [T.ok]
theorem total_attributes_data_of_descriptor_1 (x0 : E .t_descriptor) (h0 : x0.val.ok = true) (u0 : Objects.Properties.Fields) (e0 : x0.val = .fields u0) : Safe (@F.attributes_data_of_descriptor_1 x0) := by
  apply safe
  apply calcOp (k:="attributes_data_of_descriptor") (xs:=[x0.val]) r102 (by simp [h0])
  rw [e0]
  change (T.attr _).ok = true
  simp [T.ok]
theorem total_attributes_data_value_1 (x0 : E .t_attributes_data) (h0 : x0.val.ok = true) (v0 : Objects.Value) (w0 b0 c0 : Bool) (e0 : x0.val = .attr (.data v0 w0 b0 c0)) : Safe (@F.attributes_data_value_1 x0) := by
  apply safe
  apply calcOp (k:="attributes_data_value") (xs:=[x0.val]) r103 (by simp [h0])
  rw [e0]
  change (T.val _).ok = true
  simp [T.ok]
theorem total_attributes_data_with_value_2 (x0 : E .t_attributes_data) (x1 : E .t_value) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (v0 : Objects.Value) (w0 b0 c0 : Bool) (e0 : x0.val = .attr (.data v0 w0 b0 c0)) (u1 : Objects.Value) (e1 : x1.val = .val u1) : Safe (@F.attributes_data_with_value_2 x0 x1) := by
  apply safe
  apply calcOp (k:="attributes_data_with_value") (xs:=[x0.val, x1.val]) r104 (by simp [h0, h1])
  rw [e0, e1]
  change (T.attr _).ok = true
  simp [T.ok]
theorem total_attributes_data_with_writable_2 (x0 : E .t_attributes_data) (x1 : E .t_bool) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (v0 : Objects.Value) (w0 b0 c0 : Bool) (e0 : x0.val = .attr (.data v0 w0 b0 c0)) : Safe (@F.attributes_data_with_writable_2 x0 x1) := by
  apply safe
  apply calcOp (k:="attributes_data_with_writable") (xs:=[x0.val, x1.val]) r105 (by simp [h0, h1])
  rw [e0]
  change (T.attr _).ok = true
  simp [T.ok]
theorem total_attributes_data_writable_1 (x0 : E .t_attributes_data) (h0 : x0.val.ok = true) (v0 : Objects.Value) (w0 b0 c0 : Bool) (e0 : x0.val = .attr (.data v0 w0 b0 c0)) : Safe (@F.attributes_data_writable_1 x0) := by
  apply safe
  apply calcOp (k:="attributes_data_writable") (xs:=[x0.val]) r106 (by simp [h0])
  rw [e0]
  change (T.val _).ok = true
  simp [T.ok]
theorem total_attributes_update_2 (x0 : E .t_attributes) (x1 : E .t_descriptor) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (u0 : Objects.Descriptor) (e0 : x0.val = .attr u0) (u1 : Objects.Properties.Fields) (e1 : x1.val = .fields u1) : Safe (@F.attributes_update_2 x0 x1) := by
  apply safe
  apply calcOp (k:="attributes_update") (xs:=[x0.val, x1.val]) r109 (by simp [h0, h1])
  rw [e0, e1]
  change (T.attr _).ok = true
  simp [T.ok]
theorem total_attributes_with_configurable_2 (x0 : E .t_attributes) (x1 : E .t_bool) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (u0 : Objects.Descriptor) (e0 : x0.val = .attr u0) : Safe (@F.attributes_with_configurable_2 x0 x1) := by
  apply safe
  apply calcOp (k:="attributes_with_configurable") (xs:=[x0.val, x1.val]) r110 (by simp [h0, h1])
  rw [e0]
  change (T.attr _).ok = true
  simp [T.ok]
theorem total_descriptor_contains_2 (x0 : E .t_descriptor) (x1 : E .t_descriptor) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (u0 : Objects.Properties.Fields) (e0 : x0.val = .fields u0) (u1 : Objects.Properties.Fields) (e1 : x1.val = .fields u1) : Safe (@F.descriptor_contains_2 x0 x1) := by
  apply safe
  apply calcOp (k:="descriptor_contains") (xs:=[x0.val, x1.val]) r158 (by simp [h0, h1])
  rw [e0, e1]
  change (T.val _).ok = true
  simp [T.ok]
theorem total_descriptor_inconsistent_1 (x0 : E .t_descriptor) (h0 : x0.val.ok = true) (u0 : Objects.Properties.Fields) (e0 : x0.val = .fields u0) : Safe (@F.descriptor_inconsistent_1 x0) := by
  apply safe
  apply calcOp (k:="descriptor_inconsistent") (xs:=[x0.val]) r159 (by simp [h0])
  rw [e0]
  change (T.val _).ok = true
  simp [T.ok]
theorem total_descriptor_is_accessor_1 (x0 : E .t_descriptor) (h0 : x0.val.ok = true) (u0 : Objects.Properties.Fields) (e0 : x0.val = .fields u0) : Safe (@F.descriptor_is_accessor_1 x0) := by
  apply safe
  apply calcOp (k:="descriptor_is_accessor") (xs:=[x0.val]) r163 (by simp [h0])
  rw [e0]
  change (T.val _).ok = true
  simp [T.ok]
theorem total_descriptor_is_data_1 (x0 : E .t_descriptor) (h0 : x0.val.ok = true) (u0 : Objects.Properties.Fields) (e0 : x0.val = .fields u0) : Safe (@F.descriptor_is_data_1 x0) := by
  apply safe
  apply calcOp (k:="descriptor_is_data") (xs:=[x0.val]) r164 (by simp [h0])
  rw [e0]
  change (T.val _).ok = true
  simp [T.ok]
theorem total_descriptor_is_generic_1 (x0 : E .t_descriptor) (h0 : x0.val.ok = true) (u0 : Objects.Properties.Fields) (e0 : x0.val = .fields u0) : Safe (@F.descriptor_is_generic_1 x0) := by
  apply safe
  apply calcOp (k:="descriptor_is_generic") (xs:=[x0.val]) r165 (by simp [h0])
  rw [e0]
  change (T.val _).ok = true
  simp [T.ok]
theorem total_descriptor_intro_6 (x0 : E (.opt .t_value)) (x1 : E (.opt .t_bool)) (x2 : E (.opt .t_value)) (x3 : E (.opt .t_value)) (x4 : E (.opt .t_bool)) (x5 : E (.opt .t_bool)) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (h3 : x3.val.ok = true) (h4 : x4.val.ok = true) (h5 : x5.val.ok = true) (y0 : Option Objects.Value) (r0 : readOpt T.value? x0.val = some y0) (y1 : Option Bool) (r1 : readOpt T.bool? x1.val = some y1) (y2 : Option (Option Nat)) (r2 : readOpt T.acc? x2.val = some y2) (y3 : Option (Option Nat)) (r3 : readOpt T.acc? x3.val = some y3) (y4 : Option Bool) (r4 : readOpt T.bool? x4.val = some y4) (y5 : Option Bool) (r5 : readOpt T.bool? x5.val = some y5) : Safe (@F.descriptor_intro_6 x0 x1 x2 x3 x4 x5) := by
  apply safe
  apply calcOp (k:="descriptor_intro") (xs:=[x0.val, x1.val, x2.val, x3.val, x4.val, x5.val]) r160 (by simp [h0, h1, h2, h3, h4, h5])
  have hn : numeric "descriptor_intro" [x0.val, x1.val, x2.val, x3.val, x4.val, x5.val] = none := by rfl
  have hd : descriptors "descriptor_intro" [x0.val, x1.val, x2.val, x3.val, x4.val, x5.val] = some (T.fields {value := y0, writable := y1, getter := y2, setter := y3, enumerable := y4, configurable := y5}) := by
    change ((readOpt T.value? x0.val).bind fun z0 => (readOpt T.bool? x1.val).bind fun z1 => (readOpt T.acc? x2.val).bind fun z2 => (readOpt T.acc? x3.val).bind fun z3 => (readOpt T.bool? x4.val).bind fun z4 => (readOpt T.bool? x5.val).bind fun z5 => some (T.fields {value := z0, writable := z1, getter := z2, setter := z3, enumerable := z4, configurable := z5})) = _
    simp [r0, r1, r2, r3, r4, r5]
  unfold compute
  rw [hn,hd]
  change (T.fields _).ok = true
  simp [T.ok]
theorem total_descriptor_intro_data_4 (x0 : E .t_value) (x1 : E .t_bool) (x2 : E .t_bool) (x3 : E .t_bool) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (h3 : x3.val.ok = true) (u0 : Objects.Value) (e0 : x0.val = .val u0) : Safe (@F.descriptor_intro_data_4 x0 x1 x2 x3) := by
  apply safe
  apply calcOp (k:="descriptor_intro_data") (xs:=[x0.val, x1.val, x2.val, x3.val]) r161 (by simp [h0, h1, h2, h3])
  rw [e0]
  change (T.fields _).ok = true
  simp [T.ok]
theorem total_descriptor_intro_empty_0 : Safe (@F.descriptor_intro_empty_0) := by
  apply safe
  apply calcOp (k:="descriptor_intro_empty") (xs:=[]) r162 (rfl)
  change (T.fields _).ok = true
  simp [T.ok]
theorem total_descriptor_of_attributes_1 (x0 : E .t_attributes) (h0 : x0.val.ok = true) (u0 : Objects.Descriptor) (e0 : x0.val = .attr u0) : Safe (@F.descriptor_of_attributes_1 x0) := by
  apply safe
  apply calcOp (k:="descriptor_of_attributes") (xs:=[x0.val]) r166 (by simp [h0])
  rw [e0]
  change (T.fields _).ok = true
  simp [T.ok]
theorem total_descriptor_value_1 (x0 : E .t_descriptor) (h0 : x0.val.ok = true) (u0 : Objects.Properties.Fields) (e0 : x0.val = .fields u0) : Safe (@F.descriptor_value_1 x0) := by
  apply safe
  apply calcOp (k:="descriptor_value") (xs:=[x0.val]) r167 (by simp [h0])
  rw [e0]
  exact okOptVal _
theorem total_descriptor_writable_1 (x0 : E .t_descriptor) (h0 : x0.val.ok = true) (u0 : Objects.Properties.Fields) (e0 : x0.val = .fields u0) : Safe (@F.descriptor_writable_1 x0) := by
  apply safe
  apply calcOp (k:="descriptor_writable") (xs:=[x0.val]) r174 (by simp [h0])
  rw [e0]
  exact okOptBool _
theorem total_descriptor_with_configurable_2 (x0 : E .t_descriptor) (x1 : E (.opt .t_bool)) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (u0 : Objects.Properties.Fields) (e0 : x0.val = .fields u0) (y1 : Option Bool) (r1 : readOpt T.bool? x1.val = some y1) : Safe (@F.descriptor_with_configurable_2 x0 x1) := by
  apply safe
  apply calcOp (k:="descriptor_with_configurable") (xs:=[x0.val, x1.val]) r168 (by simp [h0, h1])
  rw [e0]
  have hn : numeric "descriptor_with_configurable" [.fields u0, x1.val] = none := by rfl
  have hd : descriptors "descriptor_with_configurable" [.fields u0, x1.val] = some (T.fields {u0 with configurable := y1}) := by
    change ((readOpt T.bool? x1.val).bind fun z1 => some (T.fields {u0 with configurable := z1})) = _
    simp [r1]
  unfold compute
  rw [hn,hd]
  change (T.fields _).ok = true
  simp [T.ok]
theorem total_descriptor_with_enumerable_2 (x0 : E .t_descriptor) (x1 : E (.opt .t_bool)) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (u0 : Objects.Properties.Fields) (e0 : x0.val = .fields u0) (y1 : Option Bool) (r1 : readOpt T.bool? x1.val = some y1) : Safe (@F.descriptor_with_enumerable_2 x0 x1) := by
  apply safe
  apply calcOp (k:="descriptor_with_enumerable") (xs:=[x0.val, x1.val]) r169 (by simp [h0, h1])
  rw [e0]
  have hn : numeric "descriptor_with_enumerable" [.fields u0, x1.val] = none := by rfl
  have hd : descriptors "descriptor_with_enumerable" [.fields u0, x1.val] = some (T.fields {u0 with enumerable := y1}) := by
    change ((readOpt T.bool? x1.val).bind fun z1 => some (T.fields {u0 with enumerable := z1})) = _
    simp [r1]
  unfold compute
  rw [hn,hd]
  change (T.fields _).ok = true
  simp [T.ok]
theorem total_descriptor_with_writable_2 (x0 : E .t_descriptor) (x1 : E (.opt .t_bool)) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (u0 : Objects.Properties.Fields) (e0 : x0.val = .fields u0) (y1 : Option Bool) (r1 : readOpt T.bool? x1.val = some y1) : Safe (@F.descriptor_with_writable_2 x0 x1) := by
  apply safe
  apply calcOp (k:="descriptor_with_writable") (xs:=[x0.val, x1.val]) r173 (by simp [h0, h1])
  rw [e0]
  have hn : numeric "descriptor_with_writable" [.fields u0, x1.val] = none := by rfl
  have hd : descriptors "descriptor_with_writable" [.fields u0, x1.val] = some (T.fields {u0 with writable := y1}) := by
    change ((readOpt T.bool? x1.val).bind fun z1 => some (T.fields {u0 with writable := z1})) = _
    simp [r1]
  unfold compute
  rw [hn,hd]
  change (T.fields _).ok = true
  simp [T.ok]
theorem total_descriptor_with_get_2 (x0 : E .t_descriptor) (x1 : E (.opt .t_value)) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (u0 : Objects.Properties.Fields) (e0 : x0.val = .fields u0) (y1 : Option (Option Nat)) (r1 : readOpt T.acc? x1.val = some y1) : Safe (@F.descriptor_with_get_2 x0 x1) := by
  apply safe
  apply calcOp (k:="descriptor_with_get") (xs:=[x0.val, x1.val]) r170 (by simp [h0, h1])
  rw [e0]
  have hn : numeric "descriptor_with_get" [.fields u0, x1.val] = none := by rfl
  have hd : descriptors "descriptor_with_get" [.fields u0, x1.val] = some (T.fields {u0 with getter := y1}) := by
    change ((readOpt T.acc? x1.val).bind fun z1 => some (T.fields {u0 with getter := z1})) = _
    simp [r1]
  unfold compute
  rw [hn,hd]
  change (T.fields _).ok = true
  simp [T.ok]
theorem total_descriptor_with_set_2 (x0 : E .t_descriptor) (x1 : E (.opt .t_value)) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (u0 : Objects.Properties.Fields) (e0 : x0.val = .fields u0) (y1 : Option (Option Nat)) (r1 : readOpt T.acc? x1.val = some y1) : Safe (@F.descriptor_with_set_2 x0 x1) := by
  apply safe
  apply calcOp (k:="descriptor_with_set") (xs:=[x0.val, x1.val]) r171 (by simp [h0, h1])
  rw [e0]
  have hn : numeric "descriptor_with_set" [.fields u0, x1.val] = none := by rfl
  have hd : descriptors "descriptor_with_set" [.fields u0, x1.val] = some (T.fields {u0 with setter := y1}) := by
    change ((readOpt T.acc? x1.val).bind fun z1 => some (T.fields {u0 with setter := z1})) = _
    simp [r1]
  unfold compute
  rw [hn,hd]
  change (T.fields _).ok = true
  simp [T.ok]
theorem total_descriptor_with_value_2 (x0 : E .t_descriptor) (x1 : E (.opt .t_value)) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (u0 : Objects.Properties.Fields) (e0 : x0.val = .fields u0) (y1 : Option Objects.Value) (r1 : readOpt T.value? x1.val = some y1) : Safe (@F.descriptor_with_value_2 x0 x1) := by
  apply safe
  apply calcOp (k:="descriptor_with_value") (xs:=[x0.val, x1.val]) r172 (by simp [h0, h1])
  rw [e0]
  have hn : numeric "descriptor_with_value" [.fields u0, x1.val] = none := by rfl
  have hd : descriptors "descriptor_with_value" [.fields u0, x1.val] = some (T.fields {u0 with value := y1}) := by
    change ((readOpt T.value? x1.val).bind fun z1 => some (T.fields {u0 with value := z1})) = _
    simp [r1]
  unfold compute
  rw [hn,hd]
  change (T.fields _).ok = true
  simp [T.ok]
theorem total_attributes_accessor_of_1 (x0 : E .t_attributes_accessor) (h0 : x0.val.ok = true) : Safe (@F.attributes_accessor_of_1 x0) := by
  apply safe
  apply calcOp (k:="attributes_accessor_of") (xs:=[x0.val]) r89 (by simp [h0])
  exact h0
theorem total_attributes_data_of_1 (x0 : E .t_attributes_data) (h0 : x0.val.ok = true) : Safe (@F.attributes_data_of_1 x0) := by
  apply safe
  apply calcOp (k:="attributes_data_of") (xs:=[x0.val]) r100 (by simp [h0])
  exact h0
theorem total_full_descriptor_some_1 (x0 : E .t_attributes) (h0 : x0.val.ok = true) : Safe (@F.full_descriptor_some_1 x0) := by
  apply safe
  apply calcOp (k:="full_descriptor_some") (xs:=[x0.val]) r287 (by simp [h0])
  exact h0
end JsProof.JSCert.Typed.Total
