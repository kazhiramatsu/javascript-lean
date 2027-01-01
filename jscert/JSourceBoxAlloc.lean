import JSourceOwnTests

/-! Build the real string wrapper used by red_spec_prim_new_object_string.
    This includes the preallocated string prototype. The earlier
    null-prototype observation box is not used. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 15000
set_option Elab.async false

namespace JsProof.JSCert.Source
open Concrete

open Typed Objects Objects.Properties Erasure

open Total Restore

open Values
open JsProof.Test262.StringExotic
open JsProof.Test262.BoxedBrand (Receiver Family freshId State World)


open Typed.Invariant Typed.Invariant.Window Typed.Invariant.Script.Global
open Typed.Invariant.Control Typed.Routing



open Typed.Invariant.Script.StringSteps

variable {cfg : Input} {st : E .t_state} {cx : E .t_execution_ctx}
variable {word str : Text} {locn : T}

open Typed.Total.Heap
variable {l : E .t_object_loc} {o : Object} {c m : T} {out : Getter}

def StringBox.table : Object := { prototype := some 70 }

def StringBox.raw (slots : List T) := record StringBox.table sampleClass.val (ls slots)

def StringBox.cell (str : Text) := StringBox.raw [methodEntry,ByteIndex.slotEntry str]

def StringBox.create (valid : Text.Valid str) : E .t_object :=
  F.object_with_primitive_value_2
    (F.object_with_get_own_property_2 (F.object_new_2 F.prealloc_string_proto_0 F.lit13)
      F.builtin_get_own_prop_string_0)
    (ByteIndex.asString str valid)

theorem StringBox.prototype :
    (F.prealloc_string_proto_0.val = loc 70) ∧ F.lit13 = sampleClass ∧
    (F.object_new_2 F.prealloc_string_proto_0 F.lit13).val = StringBox.raw [] :=
  by
    refine ⟨rfl,Subtype.ext rfl,?_⟩
    change op {} "object_new" [op {} "value_object" [loc 70],sampleClass.val] = _
    have clean : (loc 70).ok = true := by simp [loc,T.ok]
    have name : sampleClass.val.ok = true := by simp [sampleClass,units,T.ok]
    rw [compute_eq (v := loc 70) r1015 (single_ok clean) rfl]
    exact compute_eq r350 (both_ok clean name) rfl

theorem StringBox.exotic :
    (F.object_with_get_own_property_2 (F.object_new_2 F.prealloc_string_proto_0 F.lit13)
      F.builtin_get_own_prop_string_0).val = StringBox.raw [methodEntry] := by
  change op {} "object_with_get_own_property"
    [(F.object_new_2 F.prealloc_string_proto_0 F.lit13).val,atom "builtin_get_own_prop_string"] = _
  rw [StringBox.prototype.2.2]
  have clean : (StringBox.raw []).ok = true := by simp [StringBox.raw,record,sampleClass,units,ls,T.ok]
  rw [compute_eq (v := setSlot (StringBox.raw []) "object_get_own_prop_"
    (atom "builtin_get_own_prop_string")) r370 (both_ok clean (atom_clean _)) rfl]
  change (if slot (StringBox.raw []) "object_get_own_prop_" == atom "builtin_get_own_prop_string"
    then StringBox.raw [] else StringBox.raw ([methodEntry].mergeSort boxOrder)) = _
  rw [List.mergeSort_singleton,ite_eq_right (by decide +kernel)]

theorem StringBox.installed (s : Text) :
    setSlot (StringBox.raw [methodEntry]) "object_prim_value_" (present (units s)) =
    StringBox.cell s := by
  change (if absent == present (units s) then StringBox.raw [methodEntry]
    else StringBox.raw ([ByteIndex.slotEntry s,methodEntry].mergeSort boxOrder)) = _
  have absentEq : ¬ (absent == present (units s)) = true :=
    fun eq => (by decide : ("None" : String) ≠ "Some") (T.node.inj ((T.beq_iff _ _).mp eq)).1
  have order : ¬ boxOrder (ByteIndex.slotEntry s) methodEntry = true := by
    change ¬ boxOrder primitiveEntry methodEntry = true
    decide +kernel
  rw [List.mergeSort_pair,ite_eq_right absentEq,ite_eq_right order]
  rfl

private theorem initial_value : F.state_initial_0.val = initial := by rfl

attribute [local irreducible] JsProof.JSCert.Concrete.op

theorem StringBox.content (valid : Text.Valid str) :
    (StringBox.create valid).val = StringBox.cell str := by
  change op {} "object_with_primitive_value"
    [(F.object_with_get_own_property_2 (F.object_new_2 F.prealloc_string_proto_0 F.lit13)
      F.builtin_get_own_prop_string_0).val,op {} "value_prim" [op {} "prim_string" [units str]]] = _
  have p : Payload (units str) := payload_literal (.text _)
  have ok : (StringBox.raw [methodEntry]).ok = true := by
    simp [StringBox.raw,record,ls,T.ok,sampleClass,units,methodEntry,pair,atom]
  rw [StringBox.exotic,p.prim_string,p.value_prim,← StringBox.installed]
  exact compute_eq r372 (both_ok ok p.1) rfl

theorem StringBox.safe (str : Text) : (StringBox.cell str).ok = true := by
  simp [StringBox.cell,StringBox.raw,record,ls,T.ok,sampleClass,units,ByteIndex.slotEntry,
    methodEntry,pair,atom,present]

def StringBox.heap (str : Text) :=
  Concrete.store (initial.replaceAt 2 (.z 2)) (loc 65537) (StringBox.cell str)

theorem StringBox.allocated (valid : Text.Valid str) :
    (F.object_alloc_2 F.state_initial_0 (StringBox.create valid)).val =
    pair (loc 65537) (StringBox.heap str) := by
  change op {} "object_alloc" [F.state_initial_0.val,(StringBox.create valid).val] = _
  rw [StringBox.content,initial_value]
  exact compute_eq r323 (both_ok Total.initial_ok (StringBox.safe _)) rfl

theorem StringBox.typed (valid : Text.Valid str) :
    Has (.pair .t_object_loc .t_state) (pair (loc 65537) (StringBox.heap str)) := by
  rw [← StringBox.allocated valid]
  exact (F.object_alloc_2 F.state_initial_0 (StringBox.create valid)).property

def StringBox.pointer (valid : Text.Valid str) : E .t_object_loc :=
  ⟨loc 65537,.first (StringBox.typed valid)⟩

def StringBox.intermediate (valid : Text.Valid str) : E .t_state :=
  ⟨StringBox.heap str,.second (StringBox.typed valid)⟩

theorem StringBox.clean (str : Text) : (StringBox.heap str).ok = true := by
  refine Total.storeOK (Total.setOK 2 Total.initial_ok ?_) ?_ (StringBox.safe str) ?_
  · simp [T.ok]
  · simp [loc,T.ok]
  · change 0 < 3
    decide

theorem StringBox.link (valid : Text.Valid str) :
    F.sym42 (StringBox.pointer valid) (StringBox.intermediate valid) =
    F.object_alloc_2 F.state_initial_0 (StringBox.create valid) := by
  apply Subtype.ext
  rw [StringBox.allocated]
  exact node_eq r42 (both_ok (by simp [StringBox.pointer,loc,T.ok]) (StringBox.clean _))

theorem StringBox.ready (valid : Text.Valid str) :
    HeapReplay.Ready (StringBox.intermediate valid) (StringBox.pointer valid)
      StringBox.table sampleClass.val (StringReplay.methods str) := by
  refine ⟨StringBox.clean _,?_,by simp [StringBox.pointer,loc,T.ok],?_,StringBox.safe _⟩
  · change 0 < 3
    decide
  · change getKey (putKey (initial.atN 0) (loc 65537) (StringBox.cell str))
      (loc 65537) (.fault "dangling") = _
    exact getKey_put _ _ _ _

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.StringBox.prototype
#print axioms JsProof.JSCert.Source.StringBox.exotic
#print axioms JsProof.JSCert.Source.StringBox.installed
#print axioms JsProof.JSCert.Source.StringBox.content
#print axioms JsProof.JSCert.Source.StringBox.safe
#print axioms JsProof.JSCert.Source.StringBox.allocated
#print axioms JsProof.JSCert.Source.StringBox.typed
#print axioms JsProof.JSCert.Source.StringBox.clean
#print axioms JsProof.JSCert.Source.StringBox.link
#print axioms JsProof.JSCert.Source.StringBox.ready
