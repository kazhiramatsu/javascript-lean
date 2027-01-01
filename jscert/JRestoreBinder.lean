import JRestorePayload

/-! Only the old admitted type-token vocabulary is available on
polymorphic rules. An arbitrary T cannot be passed as a token. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 15000
set_option Elab.async false

namespace JsProof.JSCert.Restore
open Concrete Typed Erasure

abbrev rawTruth (v : T) := v = yes

def annotation (v : Slot "Type") : Ty :=
  match v.val.tag with
  | "int" => .t_int
  | "ref" => .t_ref
  | "attributes" => .t_attributes
  | "descriptor" => .t_descriptor
  | "full_descriptor" => .t_full_descriptor
  | "string" => .t_string
  | "list value" => .seq .t_value
  | "value * value" => .pair .t_value .t_value
  | _ => .t_value

def token : Ty → T
  | .t_int => atom "int"
  | .t_value => atom "value"
  | .t_ref => atom "ref"
  | .t_attributes => atom "attributes"
  | .t_descriptor => atom "descriptor"
  | .t_full_descriptor => atom "full_descriptor"
  | .t_string => atom "string"
  | .seq .t_value => atom "list value"
  | .pair .t_value .t_value => atom "value * value"
  | _ => .fault "Type"

theorem annotated (v : Slot "Type") : token (annotation v) = v.val := by
  have h := v.property
  simp (disch := decide) only [sortOK,misses,ok v] at h
  have actual : (v.val.args.isEmpty && ["int","value","ref","attributes","descriptor",
      "full_descriptor","string","list value","value * value"].contains v.val.tag) = true := h
  simp only [Bool.and_eq_true,List.isEmpty_iff,List.contains_iff_mem,List.mem_cons,List.not_mem_nil,
    or_false] at actual
  rcases actual with ⟨empty,tag⟩
  unfold annotation
  rcases v with ⟨x,_⟩
  cases x with
  | node k xs =>
    change xs = [] at empty
    subst xs
    simp only [T.tag] at tag
    simp only [T.tag]
    rcases tag with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  | _ => simp [T.tag] at tag

end JsProof.JSCert.Restore

#print axioms JsProof.JSCert.Restore.annotated
