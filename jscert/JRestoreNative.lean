import JRestoreFields

/-! Recover the six native errors from the actual legacy grammar
table. Check that every corresponding prototype is preallocated. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 15000
set_option Elab.async false

namespace JsProof.JSCert.Restore
open Concrete Typed Erasure

def formsFor (s : String) := forms.filter (fun row => row.2.2 == s)

theorem shapeMem {x : T} {s : String} (nonempty : s ≠ "") (eq : shape x = s) :
    (x.tag,x.args.length,s) ∈ formsFor s := by
  unfold shape at eq
  cases h : forms.find? (fun (k,n,_) => x.tag == k && x.args.length == n) with
  | none =>
    rw [h] at eq
    exact False.elim (nonempty eq.symm)
  | some row =>
    obtain ⟨k,n,t⟩ := row
    rw [h] at eq
    change t = s at eq
    have test := List.find?_some h
    change (x.tag == k && x.args.length == n) = true at test
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp test
    have key : x.tag = k := eq_of_beq a
    have count : x.args.length = n := eq_of_beq b
    rw [key,count,← eq]
    exact List.mem_filter.mpr ⟨List.mem_of_find?_eq_some h, by simp⟩

theorem nativeForms : formsFor "native_error" = [
    ("native_error_eval",0,"native_error"),("native_error_range",0,"native_error"),
    ("native_error_ref",0,"native_error"),("native_error_syntax",0,"native_error"),
    ("native_error_type",0,"native_error"),("native_error_uri",0,"native_error")] := by
  rfl

theorem errorShape (v : Slot "native_error") : shape v.val = "native_error" := by
  have h := v.property
  simp (disch := decide) only [sortOK,misses,ok v] at h
  have k : (shape v.val == "native_error" || "ext_" ++ shape v.val == "native_error") = true := h
  rw [Bool.or_eq_true] at k
  rcases k with k | k
  · exact eq_of_beq k
  · have h := congrArg (fun s : String => s.toList.head?) (eq_of_beq k)
    simp only [String.toList_append] at h
    exact False.elim ((by decide : some 'e' ≠ some 'n') h)

theorem native (v : Slot "native_error") :
    Has .t_native_error v.val ∧ Payload (op {} "prealloc_native_error_proto" [v.val]) := by
  have h := shapeMem (by decide) (errorShape v)
  rw [nativeForms] at h
  simp only [List.mem_cons,Prod.mk.injEq,and_true,List.not_mem_nil,or_false] at h
  have empty : v.val.args.length = 0 := by
    rcases h with h|h|h|h|h|h <;> exact h.2
  have names : v.val.tag = "native_error_eval" ∨ v.val.tag = "native_error_range" ∨
      v.val.tag = "native_error_ref" ∨ v.val.tag = "native_error_syntax" ∨
      v.val.tag = "native_error_type" ∨ v.val.tag = "native_error_uri" := by
    simpa [empty] using h
  rcases v with ⟨x,_⟩
  cases x with
  | node tag xs =>
    change xs.length = 0 at empty
    have e := List.length_eq_zero_iff.mp empty
    subst xs
    simp only [T.tag] at names
    rcases names with rfl|rfl|rfl|rfl|rfl|rfl
    · refine ⟨.native "eval" (by simp),?_⟩
      simp only [op,T.ok,List.all_cons,List.all_nil]
      exact preallocatedPayload (name := "prealloc_native_error_proto_eval") (by decide)
    · refine ⟨F.native_error_range_0.property,?_⟩
      simp only [op,T.ok,List.all_cons,List.all_nil]
      exact preallocatedPayload (name := "prealloc_native_error_proto_range") (by decide)
    · refine ⟨F.native_error_ref_0.property,?_⟩
      simp only [op,T.ok,List.all_cons,List.all_nil]
      exact preallocatedPayload (name := "prealloc_native_error_proto_ref") (by decide)
    · refine ⟨F.native_error_syntax_0.property,?_⟩
      simp only [op,T.ok,List.all_cons,List.all_nil]
      exact preallocatedPayload (name := "prealloc_native_error_proto_syntax") (by decide)
    · refine ⟨F.native_error_type_0.property,?_⟩
      simp only [op,T.ok,List.all_cons,List.all_nil]
      exact preallocatedPayload (name := "prealloc_native_error_proto_type") (by decide)
    · refine ⟨.native "uri" (by simp),?_⟩
      simp only [op,T.ok,List.all_cons,List.all_nil]
      exact preallocatedPayload (name := "prealloc_native_error_proto_uri") (by decide)
  | _ => simp [T.tag] at names

theorem fromLiteral (cfg : Input) (l : Slot "literal") (v : Slot "value")
    (g : v.val = op cfg "convert_literal_to_prim" [l.val]) :
    Payload (op {} "convert_literal_to_prim" [l.val]) := by
  rw [plain cfg _ (by decide)] at g
  rw [← g]
  exact (boxed v).payload

end JsProof.JSCert.Restore

#print axioms JsProof.JSCert.Restore.shapeMem
#print axioms JsProof.JSCert.Restore.nativeForms
#print axioms JsProof.JSCert.Restore.errorShape
#print axioms JsProof.JSCert.Restore.native
#print axioms JsProof.JSCert.Restore.fromLiteral
