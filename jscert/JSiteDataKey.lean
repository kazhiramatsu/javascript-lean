import JSiteDataGlobal

/-!
Operand evaluation for this[name] with a string literal key under the
non-strict initial context. All equalities are with the actual helper
applications for the access and the subsequent GetValue.
-/
namespace JsProof.JSCert.Typed.Invariant.PropertyRead
open Concrete Total Total.Heap Values JsProof.JSCert.Source
set_option maxRecDepth 18000
set_option maxHeartbeats 200000
set_option backward.match.sparseCases false
set_option Elab.async false
attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {name : Text}

def receiver := F.value_object_1 global
def ref (key : E .t_string) := F.ref_create_value_3 receiver key (F.execution_ctx_strict_1 cx)
def raw (name : Text) := T.node "ref" [.node "ref_base_type_value" [loc 21],units name,no]

theorem receiver_eq : receiver.val = loc 21 :=
  compute_eq (k:="value_object") (xs:=[loc 21]) r1015 (by simp [loc,T.ok]) rfl

theorem this_value : receiver = F.execution_ctx_this_binding_1 cx := by
  apply Subtype.ext
  rw [receiver_eq]
  change _ = op {} "execution_ctx_this_binding" [cx.val]
  rw [show cx.val = ctx rootLex rootLex (loc 21) no from
    projection (v:=false) (compute_eq (k:="false") (xs:=[]) r286 rfl rfl)]
  exact (compute_eq r190 (by simp [ctx,rootLex,ls,globalEnv,loc,no,flag,T.ok]) rfl).symm

theorem strict_eq : (F.execution_ctx_strict_1 cx).val = no := by
  change op {} "execution_ctx_strict" [cx.val] = _
  rw [show cx.val = ctx rootLex rootLex (loc 21) no from
    projection (v:=false) (compute_eq (k:="false") (xs:=[]) r286 rfl rfl)]
  exact compute_eq r189 (by simp [ctx,rootLex,ls,globalEnv,loc,no,flag,T.ok]) rfl

theorem coercible : ¬ (receiver = F.prim_undef_0 ∨ receiver = F.prim_null_0) := by
  have neq (x : T) (clean : x.ok = true)
      (cast : compute {} "value_prim" [x] = some x) (ne : loc 21 ≠ x) :
      loc 21 ≠ op {} "value_prim" [x] := by
    rw [compute_eq r1016 (by simp [clean]) cast]
    exact ne
  rintro (h|h) <;> have same := congrArg Subtype.val h <;> rw [receiver_eq] at same
  · change loc 21 = op {} "value_prim" [op {} "prim_undef" []] at same
    rw [compute_eq (k:="prim_undef") (xs:=[]) (v:=undef) r441 rfl rfl] at same
    exact neq undef (by simp [Concrete.undef,T.ok]) rfl (by intro h; cases h) same
  · change loc 21 = op {} "value_prim" [op {} "prim_null" []] at same
    rw [compute_eq (k:="prim_null") (xs:=[]) (v:=nullV) r438 rfl rfl] at same
    exact neq nullV (by simp [nullV,T.ok]) rfl (by intro h; cases h) same

theorem literal_eq (good : Text.Valid name) :
    F.prim_string_1 (HeapReplay.key good) =
    F.convert_literal_to_prim_1 (F.literal_string_1 (HeapReplay.key good)) := by
  apply Subtype.ext
  change op {} "prim_string" [units name] =
    op {} "convert_literal_to_prim" [op {} "literal_string" [units name]]
  rw [node_eq (xs:=[units name]) r308 (by simp [units,T.ok])]
  exact (compute_eq (v:=units name) r440 (by simp [units,T.ok]) rfl).trans
    (compute_eq r150 (by simp [units,T.ok]) rfl).symm

theorem stringify (good : Text.Valid name) :
    HeapReplay.key good = F.convert_prim_to_string_1 (F.prim_string_1 (HeapReplay.key good)) := by
  apply Subtype.ext
  change units name = op {} "convert_prim_to_string" [op {} "prim_string" [units name]]
  rw [compute_eq (v:=units name) (xs:=[units name]) r440 (by simp [units,T.ok]) rfl]
  exact (compute_eq r153 (by simp [units,T.ok]) rfl).symm

theorem ref_eq (good : Text.Valid name) : (ref (HeapReplay.key good)).val = raw name := by
  change op {} "ref_create_value" [receiver.val,units name,(F.execution_ctx_strict_1 cx).val] = _
  rw [receiver_eq,strict_eq]
  exact compute_eq r457 (by simp [loc,units,no,flag,T.ok]) rfl

theorem ref_ok (name : Text) : (raw name).ok = true := by simp [raw,loc,units,no,flag,T.ok]

theorem ref_property (good : Text.Valid name) : holds (F.ref_is_property_1 (ref (HeapReplay.key good))) := by
  change op {} "ref_is_property" [(ref (HeapReplay.key good)).val] = _
  rw [ref_eq]
  exact compute_eq r460 (by simp [ref_ok]) rfl

theorem ref_object (good : Text.Valid name) :
    F.ref_base_1 (ref (HeapReplay.key good)) = F.ref_base_type_value_1 global := by
  apply Subtype.ext
  change op {} "ref_base" [(ref (HeapReplay.key good)).val] =
    op {} "ref_base_type_value" [receiver.val]
  rw [ref_eq,receiver_eq,node_eq (xs:=[loc 21]) r455 (by simp [loc,T.ok])]
  exact compute_eq r453 (by simp [ref_ok]) rfl

theorem ref_nonprimitive (good : Text.Valid name) :
    ¬ holds (F.ref_has_primitive_base_1 (ref (HeapReplay.key good))) := by
  change op {} "ref_has_primitive_base" [(ref (HeapReplay.key good)).val] ≠ _
  rw [ref_eq,compute_eq (xs:=[raw name]) (v:=no) r458 (by simp [ref_ok]) rfl]
  intro eq
  cases eq

theorem ref_name (good : Text.Valid name) : F.ref_name_1 (ref (HeapReplay.key good)) = HeapReplay.key good := by
  apply Subtype.ext
  change op {} "ref_name" [(ref (HeapReplay.key good)).val] = units name
  rw [ref_eq]
  exact compute_eq r463 (by simp [ref_ok]) rfl

end JsProof.JSCert.Typed.Invariant.PropertyRead
