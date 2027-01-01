import JPreservationWithGet

/-!
ToObject of an already allocated pointer returns that pointer. A malformed
primitive witness cannot choose the wrapper-creation rule at the same
input. Conversion is a typed application of the supplied unary function.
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
variable {req : Query} {r : Branch.Receipt}

def conversion := atom "spec_to_object"

theorem callable : F.spec_to_object_0.val = conversion :=
  node_eq (k := "spec_to_object") (xs := []) r893 rfl

theorem invoked (k : E .t_conv) (v : E .t_value)
    (fn : k.val = conversion) (input : v.val = address n) :
    (F.alt0 k v).val = .node "spec_to_object" [address n] := by
  change op {} "apply" [k.val,v.val] = _
  rw [fn,input]
  exact compute_eq r82 (both_ok (Script.Global.atom_clean _) (pointer_clean _)) rfl

theorem no_primitive (v : E .t_prim) : (F.value_prim_1 v).val ≠ address n := by
  intro eq
  have addr := read_as r1016 rfl eq
  have good : v.val.ok = true := addr.symm ▸ pointer_clean _
  have tagged : ∃ d, v.val = .val (.primitive d) := Stored.typed v.property good
  obtain ⟨_,same⟩ := tagged
  rw [same] at addr
  cases addr

theorem convert_only (run : Execution.Derives cfg (.expr st cx e o))
    (code : e.val = .node "spec_to_object" [address n]) :
    o = F.out_ter_2 st (pointer n) := by
  cases at_spec_to_object run code (quiet rfl) with
  | red_spec_to_object_undef_or_null _ _ v _ missing _ =>
    have key := singleton (unwrap r894 code).2
    rcases missing with rfl | rfl <;> exact False.elim (no_primitive _ key)
  | red_spec_to_object_prim _ _ p _ _ _ =>
    exact False.elim (no_primitive p (singleton (unwrap r894 code).2))
  | red_spec_to_object_object _ _ l =>
    have key : l = pointer n := Subtype.ext (read_as r1015 rfl (singleton (unwrap r894 code).2))
    rw [key]

theorem convert :
    Execution.Derives cfg (.expr st cx (F.alt0 F.spec_to_object_0 (boxed n))
      (F.out_ter_2 st (pointer n))) := by
  have call : F.alt0 F.spec_to_object_0 (boxed n) = F.spec_to_object_1 (boxed n) := by
    apply Subtype.ext
    rw [invoked _ _ callable (boxed_value n)]
    change _ = op {} "spec_to_object" [(boxed n).val]
    rw [boxed_value]
    exact (node_eq r894 (single_ok (pointer_clean _))).symm
  rw [call]
  exact .red_spec_to_object_object _ _ _

def Prepared.receipt (h : Prepared st.val n) := F.vret_2 h.store (boxed n)

theorem Prepared.receipt_eq (h : Prepared st.val n) :
    h.receipt.val = answer h.store.val (address n) := by
  change op {} "vret" [h.store.val,(boxed n).val] = _
  rw [boxed_value]
  exact compute_eq r1018 (both_ok h.final.clean h.value.clean) rfl

theorem Prepared.returned (h : Prepared st.val n)
    (d : Execution.Derives cfg (.spec st cx req r))
    (code : req.val = .node "spec_expr_get_value_conv_2" [normalOut h.store.val (address n)]) :
    r = h.receipt := by
  cases at_spec_expr_get_value_conv_2 d code
    (quiet_normal rfl h.final (.value h.value)) with
  | red_spec_expr_get_value_conv_2 _ post _ v =>
    obtain ⟨state,input⟩ := read_out (singleton (unwrap r728 code).2)
    have seen : post = h.store := Subtype.ext state
    have actual : v = boxed n := Subtype.ext (input.trans (boxed_value _).symm)
    rw [seen,actual]
    rfl

theorem Prepared.converted (h : Prepared st.val n)
    (d : Execution.Derives cfg (.spec st cx req r))
    (code : req.val = .node "spec_expr_get_value_conv_1"
      [conversion,answer h.store.val (address n)]) : r = h.receipt := by
  cases at_spec_expr_get_value_conv_1 d code (quiet rfl) with
  | red_spec_expr_get_value_conv_1 _ post _ fn v _ _ toObject tail =>
    obtain ⟨call,value⟩ := pair_args (unwrap r727 code).2
    obtain ⟨state,addr⟩ := read_answer value
    have same : post = h.store := Subtype.ext state
    have result := convert_only toObject (invoked fn v call addr)
    rw [result,same] at tail
    apply h.returned tail
    change op {} "spec_expr_get_value_conv_2" [h.out.val] = _
    rw [h.out_eq]
    exact node_eq r728 (single_ok (normal_ok h.final h.value))

end JsProof.JSCert.Typed.Invariant.WithStmt
