import JSitePlainWrite

/-!
The five shape checks in JsPrettyRules.v:4461–4472 leave other own
properties unspecified. JsCorrectness.v:2678–2682 supplies one precise
witness for the interpreter. The second witness below adds an unrelated
own property. This is a proof about the original typed relation only.
-/
namespace JsProof.JSCert.Typed.NoSymbols.StringBox
open Concrete Objects Total Invariant
set_option maxRecDepth 18000
set_option maxHeartbeats 7000000
set_option Elab.async false
set_option backward.match.sparseCases false

def ord (a b : T) := decide ((a.atN 0).tag ≤ (b.atN 0).tag)
theorem reversed (x y : T) (e : ord x y = false) :
    [x,y].mergeSort ord = [y,x] := by
  rw [List.mergeSort]
  simp [List.MergeSort.Internal.splitInTwo_fst, List.MergeSort.Internal.splitInTwo_snd,e]

def raw : Object := {prototype:=some 70}
def entries := ls [
    pair (atom "object_get_own_prop_") (atom "builtin_get_own_prop_string"),
    pair (atom "object_prim_value_") (present (units []))]
def atObject (o : Object) := T.node "object" [.obj o,text "String",entries]
def standard :=
  F.object_with_primitive_value_2
    (F.object_with_get_own_property_2
      (F.object_new_2 F.prealloc_string_proto_0 F.lit13)
      F.builtin_get_own_prop_string_0) F.lit1

def proto : E .t_value := F.prealloc_string_proto_0
def propKind := atom "builtin_get_own_prop_string"

theorem proto_eq : proto.val = loc 70 := by
  change op {} "value_object" [loc 70] = _
  exact compute_eq r1015 (by simp [T.ok,loc]) rfl

theorem kind_eq : F.builtin_get_own_prop_string_0.val = propKind :=
  node_eq (k:="builtin_get_own_prop_string") (xs:=[]) r133 rfl

theorem string_eq : (show E .t_value from F.lit1).val = units [] := by
  change op {} "value_prim" [(F.prim_string_1 F.lit1).val] = _
  have inner : (F.prim_string_1 F.lit1).val = units [] := by
    change op {} "prim_string" [units []] = _
    exact compute_eq r440 (by simp [T.ok,units]) rfl
  rw [inner]
  exact compute_eq r1016 (by simp [T.ok,units]) rfl

theorem raw_eq : (F.object_new_2 proto F.lit13).val =
    .node "object" [.obj raw,text "String",nilV] := by
  change op {} "object_new" [proto.val,text "String"] = _
  rw [proto_eq]
  exact compute_eq r350 (by simp [T.ok,loc,text,units]) rfl

def prepared := T.node "object" [.obj raw,text "String",
  ls [pair (atom "object_get_own_prop_") propKind]]

theorem prepared_eq : (F.object_with_get_own_property_2 (F.object_new_2 proto F.lit13)
    F.builtin_get_own_prop_string_0).val = prepared := by
  change op {} "object_with_get_own_property"
    [(F.object_new_2 proto F.lit13).val,F.builtin_get_own_prop_string_0.val] = _
  rw [raw_eq,kind_eq]
  apply compute_eq r370 (by simp [T.ok,propKind,atom,nilV,text,units])
  change some (setSlot (.node "object" [.obj raw,text "String",nilV]) "object_get_own_prop_" propKind) = _
  unfold setSlot
  dsimp only
  rw [ite_eq_right (by decide)]
  change some (T.replaceAt _ 2 (ls ([pair (atom "object_get_own_prop_") propKind].mergeSort ord))) = _
  rw [List.mergeSort_singleton]
  rfl

theorem standard_at : standard.val = atObject raw := by
  change op {} "object_with_primitive_value"
    [(F.object_with_get_own_property_2 (F.object_new_2 proto F.lit13)
      F.builtin_get_own_prop_string_0).val,(show E .t_value from F.lit1).val] = _
  rw [prepared_eq,string_eq]
  apply compute_eq r372 (by simp [T.ok,prepared,ls,pair,propKind,atom,text,units])
  change some (setSlot prepared "object_prim_value_" (present (units []))) = _
  unfold setSlot
  dsimp only
  rw [ite_eq_right (by decide)]
  change some (T.replaceAt _ 2 (ls ([pair (atom "object_prim_value_") (present (units [])),
      pair (atom "object_get_own_prop_") propKind].mergeSort ord))) = _
  rw [reversed _ _ (by decide)]
  rfl

def extra := Descriptor.data (.symbol 0) false false false
def dirty := raw.put (.string [120]) extra
def size := Descriptor.data (.primitive (.number (.ofNat 0))) false false false
def installed := dirty.put (.string [108,101,110,103,116,104]) size

theorem extra_typed : Has .t_attributes (.attr extra) := by
  let data : E .t_attributes_data := ⟨.attr extra,.data (.symbol 0) false false false⟩
  have e : (F.attributes_data_of_1 data).val = data.val :=
    compute_eq (k:="attributes_data_of") (xs:=[data.val]) r100 (by simp [data,T.ok]) rfl
  have H := (F.attributes_data_of_1 data).property
  rw [e] at H
  exact H

theorem size_typed : Has .t_attributes (.attr size) := by
  let data : E .t_attributes_data := ⟨.attr size,.data (.primitive (.number (.ofNat 0))) false false false⟩
  have e : (F.attributes_data_of_1 data).val = data.val :=
    compute_eq (k:="attributes_data_of") (xs:=[data.val]) r100 (by simp [data,T.ok]) rfl
  have H := (F.attributes_data_of_1 data).property
  rw [e] at H
  exact H

def bad : E .t_object :=
  ⟨atObject dirty,.objectUpdate (show Has .t_object (atObject raw) from standard_at ▸ standard.property)
    (.utf16 [120] (by simp)) extra_typed⟩

def written : E .t_object :=
  ⟨atObject installed,.objectUpdate bad.property
    (.utf16 [108,101,110,103,116,104] (by simp)) size_typed⟩

theorem at_ok (o : Object) : (atObject o).ok = true := by
  simp [atObject,entries,ls,pair,present,atom,text,units,T.ok]
theorem extra_after_length : installed.own (.string [120]) = some extra := by rfl

theorem forbidden : ¬ Free written.val := by
  intro h
  have valid : Record installed := h.part 0
  exact valid _ _ extra_after_length

theorem badClean : bad.val.ok = true := at_ok dirty
theorem first : F.object_proto__1 bad = F.prealloc_string_proto_0 := by
  apply Subtype.ext
  rw [show (show E .t_value from F.prealloc_string_proto_0).val = loc 70 from proto_eq]
  exact compute_eq (xs:=[bad.val]) (k:="object_proto_") r358 (by simp [badClean]) rfl
theorem second : F.object_class__1 bad = F.lit13 := by
  apply Subtype.ext
  exact compute_eq (xs:=[bad.val]) (k:="object_class_") r331 (by simp [badClean]) rfl
theorem third : F.object_extensible__1 bad = F.true_0 := by
  apply Subtype.ext
  exact compute_eq (xs:=[bad.val]) (k:="object_extensible_") r338 (by simp [badClean]) rfl
theorem fourth :
    F.object_prim_value__1 bad = F.Some_1 (show E .t_value from F.lit1) := by
  apply Subtype.ext
  have some : (F.Some_1 (show E .t_value from F.lit1)).val = present (units []) := by
    change op {} "Some" [(show E .t_value from F.lit1).val] = _
    rw [string_eq]
    exact node_eq (xs:=[units []]) r70 (by simp [units,T.ok])
  rw [some]
  exact compute_eq (xs:=[bad.val]) (k:="object_prim_value_") r353 (by simp [badClean]) rfl
theorem fifth : F.object_get_own_prop__1 bad = F.builtin_get_own_prop_string_0 := by
  apply Subtype.ext
  rw [kind_eq]
  exact compute_eq (xs:=[bad.val]) (k:="object_get_own_prop_") r344 (by simp [badClean]) rfl

end JsProof.JSCert.Typed.NoSymbols.StringBox
