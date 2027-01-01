import JRestoreGuards

/-! Transparent casts on well-sorted and closed operands. The
conditions on an arbitrary T do not follow from its outer tag. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 15000
set_option Elab.async false

namespace JsProof.JSCert.Restore
open Concrete Typed Erasure

theorem undefinedPayload : Payload undef := ⟨by simp [undef,T.ok],by decide,fun _ => nofun⟩

theorem objectPayload (i : Nat) : Payload (loc i) :=
  ⟨by simp [loc,T.ok],by exact (by decide : ("" : String) ≠ "res"),fun _ => nofun⟩

theorem preallocatedPayload {name : String} (h : preNames.idxOf name < preNames.length) :
    Payload (pre name) := by
  rw [pre,ite_eq_left h]
  exact objectPayload _

theorem array_protoPayload : Payload (op {} "prealloc_array_proto" []) :=
  preallocatedPayload (name := "prealloc_array_proto") (by decide)

theorem bool_protoPayload : Payload (op {} "prealloc_bool_proto" []) :=
  preallocatedPayload (name := "prealloc_bool_proto") (by decide)

theorem error_protoPayload : Payload (op {} "prealloc_error_proto" []) :=
  preallocatedPayload (name := "prealloc_error_proto") (by decide)

theorem function_protoPayload : Payload (op {} "prealloc_function_proto" []) :=
  preallocatedPayload (name := "prealloc_function_proto") (by decide)

theorem globalPayload : Payload (op {} "prealloc_global" []) :=
  preallocatedPayload (name := "prealloc_global") (by decide)

theorem number_protoPayload : Payload (op {} "prealloc_number_proto" []) :=
  preallocatedPayload (name := "prealloc_number_proto") (by decide)

theorem object_protoPayload : Payload (op {} "prealloc_object_proto" []) :=
  preallocatedPayload (name := "prealloc_object_proto") (by decide)

theorem string_protoPayload : Payload (op {} "prealloc_string_proto" []) :=
  preallocatedPayload (name := "prealloc_string_proto") (by decide)

theorem textPayload (s : String) : Payload (text s) := payload_literal (.text _)

theorem taggedTextPayload (s : String) : Payload (op {} "%string" [text s]) := by
  have e : op {} "%string" [text s] = text s := by
    simp only [op,(textPayload s).1,List.all_cons,List.all_nil]
    rfl
  rw [e]
  exact textPayload s

theorem negated (b : Slot "bool") (k : String) (t : k = "neg" ∨ k = "negb") :
    Payload (op {} k [b.val]) := by
  have e : op {} k [b.val] = flag (b.val == no) := by
    rcases t with rfl|rfl <;> simp only [op,ok b,List.all_cons,List.all_nil] <;> rfl
  rw [e]
  exact payload_literal (.flag _)

theorem intPayload (i : Int) : Payload (op {} "JsNumber.of_int" [.z i]) := by
  have e : op {} "JsNumber.of_int" [.z i] = num (.ofInt i) := by
    simp only [op,T.ok,List.all_cons,List.all_nil]
    rfl
  rw [e]
  exact payload_literal (.number _)

theorem castInteger (i : Slot "int") : Payload (op {} "JsNumber.of_int" [i.val]) := by
  have h := i.property
  simp (disch := decide) only [sortOK,misses,ok i] at h
  rcases i with ⟨x,_⟩
  cases x with
  | z n => exact intPayload n
  | _ => exact False.elim (Bool.false_ne_true h)

theorem countPayload {s : String} (v : Slot s) :
    Payload (op {} "JsNumber.of_int" [op {} "length" [v.val]]) := by
  have e : op {} "length" [v.val] = .z v.val.args.length := by
    simp only [op,ok v,List.all_cons,List.all_nil]
    rfl
  rw [e]
  exact intPayload _

theorem sizePayload (v : Slot "string") :
    Payload (op {} "JsNumber.of_int" [op {} "String.length" [v.val]]) := by
  have tag := named v .string
  rcases v with ⟨x,_⟩
  cases x with
  | val a =>
    cases a with
    | primitive d =>
      cases d with
      | text u =>
        have e : op {} "String.length" [units u] = .z u.length := by
          simp only [op,units,T.ok,List.all_cons,List.all_nil]
          rfl
        change Payload (op {} "JsNumber.of_int" [op {} "String.length" [units u]])
        rw [e]
        exact intPayload _
      | _ => simp [T.ty] at tag
    | _ => simp [T.ty] at tag
  | _ => simp [T.ty] at tag

theorem dataWrapped (v : Slot "attributes_data") :
    Payload (op {} "attributes_data_of" [v.val]) := by
  rw [(data v).2.attributes_data_of]
  exact (data v).2

theorem accessorWrapped (v : Slot "attributes_accessor") :
    Payload (op {} "attributes_accessor_of" [v.val]) := by
  rw [(accessor v).2.attributes_accessor_of]
  exact (accessor v).2

theorem objectWrapped (v : Slot "object_loc") : Payload (op {} "value_object" [v.val]) := by
  rw [(namedPayload v .object).value_object]
  exact namedPayload v .object

end JsProof.JSCert.Restore

#print axioms JsProof.JSCert.Restore.undefinedPayload
#print axioms JsProof.JSCert.Restore.objectPayload
#print axioms JsProof.JSCert.Restore.preallocatedPayload
#print axioms JsProof.JSCert.Restore.array_protoPayload
#print axioms JsProof.JSCert.Restore.bool_protoPayload
#print axioms JsProof.JSCert.Restore.error_protoPayload
#print axioms JsProof.JSCert.Restore.function_protoPayload
#print axioms JsProof.JSCert.Restore.globalPayload
#print axioms JsProof.JSCert.Restore.number_protoPayload
#print axioms JsProof.JSCert.Restore.object_protoPayload
#print axioms JsProof.JSCert.Restore.string_protoPayload
#print axioms JsProof.JSCert.Restore.textPayload
#print axioms JsProof.JSCert.Restore.taggedTextPayload
#print axioms JsProof.JSCert.Restore.negated
#print axioms JsProof.JSCert.Restore.intPayload
#print axioms JsProof.JSCert.Restore.castInteger
#print axioms JsProof.JSCert.Restore.countPayload
#print axioms JsProof.JSCert.Restore.sizePayload
#print axioms JsProof.JSCert.Restore.dataWrapped
#print axioms JsProof.JSCert.Restore.accessorWrapped
#print axioms JsProof.JSCert.Restore.objectWrapped
