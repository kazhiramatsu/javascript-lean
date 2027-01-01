import JPreservationLocalInstall

/-!
The declarative table is computed independently, by scanning the
program's names in order. The relational proof accounts for the
intermediate HasBinding result at each step and the final state.
-/
namespace JsProof.JSCert.Typed.Invariant.Local
open Concrete Total Total.Heap Window Control
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {s t l d m k x y z v old : T} {n : Nat}

open Script.Global (Expression quiet quiet_normal)
variable {cfg : Input} {st : St} {cx : Ctx} {e : Expression} {out : Out}
variable {free strict : Bool}

variable {post next : St} {xs : List T} {bit : Bool}
  {env : E .t_env_loc}
open Script.Global (nil_eq six variables_empty false_bit bit_out)

theorem Prepare.run (h : Prepare cfg st cx l k free strict bit next)
    (rest : Hoisted cfg next cx l xs free strict post) :
    Execution.Derives cfg (.expr st cx
      (F.spec_binding_inst_var_decls_4 h.place.ptr (F.sym47 h.place.key rest.names)
        (Branch.bit free) (Branch.bit strict))
      (F.out_void_1 post)) := by
  cases bit with
  | true =>
    obtain rfl := h.preserve rfl
    exact .red_spec_binding_inst_var_decls_cons _ _ _ _ _ _ _ _ _
      (Asked.run (answer := F.true_0) h.checked h.place (compute_eq (xs := []) r996 rfl rfl))
      (.red_spec_binding_inst_var_decls_1_true _ _ _ _ _ _ _ _ _
        (rest.run (env := h.place.ptr) rfl))
  | false =>
    refine .red_spec_binding_inst_var_decls_cons _ _ _ _ _ _ _ _ _
      (Asked.run (answer := F.false_0) h.checked h.place false_bit)
      (.red_spec_binding_inst_var_decls_1_false (F.out_void_1 next) _ _ _ _ _ _ _ _ _ ?_
        (.red_spec_binding_inst_var_decls_2 _ _ _ _ _ _ _ _
          (rest.run (env := h.place.ptr) rfl)))
    exact ((h.create rfl).iff
      (seed_eq (env := h.place.ptr) (k := h.place.key)
        (a := Branch.bit free) (b := Branch.bit strict)
        h.place.name h.place.live_key rfl rfl)).mpr (Catch.void_eq h.final)

theorem Hoisted.cons (h : Prepare cfg st cx l k free strict bit next)
    (rest : Hoisted cfg next cx l xs free strict post) :
    Hoisted cfg st cx l (k :: xs) free strict post := by
  have list : (F.sym47 h.place.key rest.names).val = ls (k :: xs) :=
    compute_eq r47 (both_ok h.place.name.clean rest.keys.clean) rfl
  have keys : Source (.seq .t_string) (ls (k :: xs)) :=
    .cons (.text h.place.name) rest.keys
  refine ⟨h.place.state,keys,list ▸ (F.sym47 h.place.key rest.names).property,
    h.place.live,rest.final,h.frame.trans rest.frame,
    ⟨⟨_,_,?_,Catch.void_eq rest.final,h.run rest⟩,fun run code => h.force rest run code⟩⟩
  change op {} _ [l,(F.sym47 h.place.key rest.names).val,flag free,flag strict] = _
  rw [list]
  exact node_eq r537 (Catch.four_ok h.place.live_key keys.clean
    (Branch.boolean_clean _) (Branch.boolean_clean _))

/-- The result table and store are both kept because every write consumes
the table of its predecessor, not the table from the initial state. -/
def prepareVars (l : T) (free : Bool) (s d : T) : List T → T × T
  | [] => (s,d)
  | k :: xs =>
    if getKey d k == absent then prepareVars l free (made s l d k free) (seeded d k free) xs
    else prepareVars l free s d xs

theorem Record.hoist (h : Record st.val l d) (valid : ∀ k ∈ xs, Name k)
    (free strict : Bool) :
    let image := prepareVars l free st.val d xs
    ∃ post : St, post.val = image.1 ∧ Record post.val l image.2 ∧
      Hoisted cfg st cx l xs free strict post := by
  induction xs generalizing st d with
  | nil => exact ⟨st,rfl,h,.nil h.state h.live⟩
  | cons k xs ih =>
    have name := valid k (.head _)
    have tail : ∀ q ∈ xs, Name q := fun q seen => valid q (.tail _ seen)
    rw [prepareVars]
    by_cases hit : getKey d k = absent
    · rw [ite_eq_left ((T.beq_iff _ _).mpr hit)]
      obtain ⟨end_,same,kept,run⟩ := ih (st := h.next name free)
        (h.newCell name free).toRecord tail
      exact ⟨end_,same,kept,.cons (h.fresh name hit) run⟩
    · rw [ite_eq_right (fun seen => hit ((T.beq_iff _ _).mp seen))]
      obtain ⟨end_,same,kept,run⟩ := ih h tail
      exact ⟨end_,same,kept,.cons (h.exists_already name hit) run⟩

theorem Record.repeated (h : Record st.val l d) (name : Name k)
    (missing : getKey d k = absent) (free strict : Bool) :
    Hoisted cfg st cx l [k,k] free strict (h.next name free) := by
  have body : Cell (h.next name free).val l (seeded d k free) k free Concrete.undef :=
    h.newCell name free
  have present : getKey (seeded d k free) k ≠ absent :=
    (body.contains name).mp body.found
  exact .cons (h.fresh name missing)
    (.cons (body.exists_already name present) (.nil body.state body.live))

end JsProof.JSCert.Typed.Invariant.Local
