import JPreservationWithChoice
import JExecutionIntro

/-!
Inversion of new Object() with an empty actual list. The type branches
for wrapping arbitrary arguments and the overloaded constructor dispatch
cannot describe this execution.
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

def constructor := F.spec_construct_prealloc_2 F.prealloc_object_0 F.nil_0

def Prepared.out (h : Prepared st.val n) : Out := F.out_ter_2 h.store (pointer n)

theorem Prepared.out_eq (h : Prepared st.val n) :
    h.out.val = normalOut (allocated st.val n) (address n) := by
  change op {} "out_ter" [h.store.val,op {} "res_normal"
    [op {} "resvalue_value" [(boxed n).val]]] = _
  rw [boxed_value]
  exact emit_value h.final (v := address n) h.value

theorem Prepared.new_object (h : Prepared st.val n) (d : Execution.Derives cfg (.expr st cx e o))
    (code : e.val = .node "spec_call_object_new_1" [Concrete.undef]) : o = h.out := by
  have forced (v : Branch.V)
      (eq : v.val = Concrete.undef) :
      (F.type_of_1 v).val = atom "type_undef" := by
    change op {} "type_of" [v.val] = _
    rw [eq]
    exact compute_eq r1001 (single_ok Catch.undef_clean) rfl
  cases at_spec_call_object_new_1 d code (quiet rfl) with
  | red_spec_call_object_new_1_object _ _ v guard =>
    have eq := forced v (singleton (unwrap r636 code).2)
    rw [guard] at eq
    have diff : F.type_object_0.val = atom "type_object" := node_eq (xs := []) r1000 rfl
    rw [diff] at eq
    exact False.elim ((by decide : ("type_object" : String) ≠ "type_undef") (T.node.inj eq).1)
  | red_spec_call_object_new_1_prim _ _ v typ _ past cases _ =>
    have eq := forced v (singleton (unwrap r636 code).2)
    rw [← past] at eq
    have str : F.type_string_0.val = atom "type_string" := node_eq (xs := []) r1002 rfl
    have boo : F.type_bool_0.val = atom "type_bool" := node_eq (xs := []) r997 rfl
    have num : F.type_number_0.val = atom "type_number" := node_eq (xs := []) r999 rfl
    rcases cases with rfl | rfl | rfl
    · rw [str] at eq; exact False.elim ((by decide : ("type_string" : String) ≠ "type_undef") (T.node.inj eq).1)
    · rw [boo] at eq; exact False.elim ((by decide : ("type_bool" : String) ≠ "type_undef") (T.node.inj eq).1)
    · rw [num] at eq; exact False.elim ((by decide : ("type_number" : String) ≠ "type_undef") (T.node.inj eq).1)
  | red_spec_call_object_new_1_null_or_undef _ _ _ obj l t _ body alloc =>
    subst obj
    have data : op {} "," [l.val,t.val] = pair (address n) (allocated st.val n) :=
      (congrArg Subtype.val alloc).trans h.alloc_pair
    obtain ⟨lh,th⟩ := pair_args (unwrap r42 data).2
    have locEq : l = pointer n := Subtype.ext lh
    have nextEq : t = h.store := Subtype.ext th
    rw [locEq,nextEq]
    rfl

theorem Prepared.constructed (h : Prepared st.val n)
    (d : Execution.Derives cfg (.expr st cx e o))
    (code : e.val = .node "spec_construct_prealloc" [loc 49,nilV]) : o = h.out := by
  cases at_spec_construct_prealloc d code (quiet rfl) with
  | red_spec_call_object_new _ _ args v _ check tail =>
    have nil : args = F.nil_0 :=
      Subtype.ext ((pair_args (unwrap r666 code).2).2.trans (nil_eq _).symm)
    rw [nil] at check
    apply h.new_object tail
    rw [(arguments v).mp check]
    change op {} "spec_call_object_new_1" [(F.value_prim_1 F.undef_0).val] = _
    rw [undef_value]
    exact node_eq r636 (single_ok Catch.undef_clean)
  | red_spec_call_array_new_no_args | red_spec_call_array_new_multiple_args
  | red_spec_call_array_new_single_arg =>
    exact False.elim (distinct r382 (by intro e; cases e) (pair_args (unwrap r666 code).2).1)
  | red_spec_construct_string_empty | red_spec_construct_string_non_empty =>
    exact False.elim (distinct r428 (by intro e; cases e) (pair_args (unwrap r666 code).2).1)
  | red_spec_construct_bool =>
    exact False.elim (distinct r389 (by intro e; cases e) (pair_args (unwrap r666 code).2).1)
  | red_spec_construct_number_nil | red_spec_construct_number_not_nil =>
    exact False.elim (distinct r407 (by intro e; cases e) (pair_args (unwrap r666 code).2).1)
  | red_spec_construct_error =>
    exact False.elim (distinct r393 (by intro e; cases e) (pair_args (unwrap r666 code).2).1)
  | red_spec_construct_native_error _ _ _ _ err _ _ _ =>
    exact False.elim (no_native err (pair_args (unwrap r666 code).2).1)
  | red_spec_construct_implementation _ _ p _ _ enabled =>
    have eq : op {} "implementation_prealloc" [p.val] = yes := enabled
    rw [compute_eq (v := no) r296 (single_ok
      (single_arg (by rw [eq]; exact Branch.boolean_clean true))) rfl] at eq
    cases eq

theorem constructor_eq : constructor.val = .node "spec_construct_prealloc" [loc 49,nilV] := by
  change op {} "spec_construct_prealloc" [F.prealloc_object_0.val,(@F.nil_0 .t_value).val] = _
  rw [constructor_address,nil_eq]
  exact node_eq r666 (by simp [nilV,atom,loc,T.ok])

theorem Prepared.create (h : Prepared st.val n) :
    Execution.Derives cfg (.expr st cx constructor h.out) :=
  .red_spec_call_object_new st cx F.nil_0 F.undef_0 h.out ((arguments _).mpr rfl)
    (.red_spec_call_object_new_1_null_or_undef st cx _ ordinary (pointer n) h.store
      (.inr rfl) rfl h.allocate)

end JsProof.JSCert.Typed.Invariant.WithStmt
