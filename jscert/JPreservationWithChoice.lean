import JPreservationWithLayout
import JSiteTyped

/-!
Identify the exact preallocation branch for Object(). In particular,
a typed native-error selector cannot stand in for the Object constructor.
The optional first argument is read through the real arguments_from guard.
-/
namespace JsProof.JSCert.Typed.Invariant.WithStmt
open Concrete Total Total.Heap Window Control
open Script.Global (Ptr Expression quiet quiet_normal)
set_option maxHeartbeats 2200000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Input} {st next : St} {cx : Ctx} {o : Out} {e : Expression}
variable {s t c x y z : T} {n : Nat}

theorem preset {k : String} (rt : route k 0 = some (k,0,"pre")) :
    op {} k [] = pre k := by
  unfold route at rt
  simp [op,rt]

theorem constructor_address : F.prealloc_object_0.val = loc 49 :=
  (preset r410).trans rfl

theorem distinct {k : String} (rt : route k 0 = some (k,0,"pre"))
    (other : pre k ≠ loc 49) : op {} k [] ≠ loc 49 :=
  fun h => other ((preset rt).symm.trans h)

theorem no_native (x : E .t_native_error) : (F.prealloc_native_error_1 x).val ≠ loc 49 := by
  intro hit
  change op {} "prealloc_native_error" [x.val] = _ at hit
  have ok : x.val.ok = true := single_arg (by rw [hit]; simp [loc,T.ok])
  have allowed : ∃ k, x.val = atom k ∧
      k ∈ ["native_error_eval","native_error_ref","native_error_range",
           "native_error_syntax","native_error_type","native_error_uri"] := Stored.typed x.property ok
  obtain ⟨k,eq,mem⟩ := allowed
  rw [compute_eq (v := pre ("prealloc_" ++ x.val.tag)) r405 (single_ok ok) rfl,eq] at hit
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl <;> cases hit

theorem nil_eq (a : Ty) : (@F.nil_0 a).val = nilV :=
  compute_eq (k := "nil") (xs := []) r321 rfl rfl

theorem no_cons (a b : T) : op {} "::" [a,b] ≠ nilV := by
  intro h
  have valid := node_inputs h
  rw [compute_eq (v := ls (a :: b.args)) r47 valid rfl] at h
  cases h

theorem argument_guard (v : T) :
    op {} "arguments_from" [nilV,op {} "::" [v,nilV]] = yes ↔ v = Concrete.undef := by
  have choice (ok : v.ok = true) :
      op {} "arguments_from" [nilV,op {} "::" [v,nilV]] = flag (v == Concrete.undef) := by
    have nil : nilV.ok = true := by simp [nilV,atom,T.ok]
    rw [compute_eq (v := ls [v]) r47 (both_ok ok nil) rfl]
    exact compute_eq r85 (both_ok nil (by simp [ls,T.ok,ok])) (by
      change some (flag ((v == Concrete.undef) && true)) = _
      rw [Bool.and_true])
  constructor
  · intro guard
    have clean : (op {} "arguments_from" [nilV,op {} "::" [v,nilV]]).ok = true :=
      by rw [guard]; exact Branch.boolean_clean true
    have cons : (op {} "::" [v,nilV]).ok = true := by simpa [nilV,atom,T.ok] using inputs clean
    have ok : v.ok = true := by simpa [nilV,atom,T.ok] using inputs cons
    rw [choice ok] at guard
    apply (T.beq_iff _ _).mp
    cases h : v == Concrete.undef
    · rw [h] at guard
      cases guard
    · rfl
  · rintro rfl
    rw [choice Catch.undef_clean,(T.beq_iff _ _).mpr rfl]
    rfl

theorem undef_value : (F.value_prim_1 F.undef_0).val = Concrete.undef := by
  change op {} "value_prim" [op {} "undef" []] = _
  rw [compute_eq (xs := []) (v := Concrete.undef) r1012 rfl rfl]
  exact compute_eq r1016 (single_ok Catch.undef_clean) rfl

theorem arguments (v : E .t_value) :
    holds (F.arguments_from_2 F.nil_0 (F.sym47 v F.nil_0)) ↔ v = F.undef_0 := by
  change op {} "arguments_from" [(@F.nil_0 .t_value).val,
    op {} "::" [v.val,(@F.nil_0 .t_value).val]] = yes ↔ _
  rw [nil_eq,argument_guard]
  exact ⟨fun h => Subtype.ext (h.trans undef_value.symm),fun h => h ▸ undef_value⟩

end JsProof.JSCert.Typed.Invariant.WithStmt
