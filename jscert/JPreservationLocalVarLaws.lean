import JPreservationLocalVariables

/-!
A complete pointwise specification of the variable table after
instantiation. Duplicates do not reset the first binding. Each
initially missing declaration becomes the selected mutable binding
of undefined. Unmentioned names and pre-existing bindings are kept.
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

theorem table_semantics (u : UniqueKeys d) (xs : List T) (s l k : T) (free : Bool) :
    let after := (prepareVars l free s d xs).2
    (k ∈ xs → getKey d k = absent → getKey after k = pair (mode free) Concrete.undef) ∧
    (getKey d k ≠ absent ∨ k ∉ xs → getKey after k = getKey d k) := by
  induction xs generalizing s d with
  | nil => exact ⟨(by intro h; cases h),fun _ => rfl⟩
  | cons head tail ih =>
    rw [prepareVars]
    by_cases miss : getKey d head = absent
    · rw [ite_eq_left ((T.beq_iff _ _).mpr miss)]
      have rest := ih (s := made s l d head free)
        (d := seeded d head free) (u.put _ _)
      by_cases same : k = head
      · subst head
        have written : getKey (seeded d k free) k = pair (mode free) Concrete.undef :=
          getKey_put _ _ _ _
        have found : getKey (seeded d k free) k ≠ absent := by
          rw [written]
          exact fun eq => (by decide : ("," : String) ≠ "None") (T.node.inj eq).1
        refine ⟨fun _ _ => (rest.2 (.inl found)).trans written,?_⟩
        rintro (h | h)
        · exact False.elim (h miss)
        · exact False.elim (h (.head _))
      · have kept : getKey (seeded d head free) k = getKey d k := getKey_other u same _ _
        refine ⟨?_,?_⟩
        · intro member none
          exact rest.1 ((List.mem_cons.mp member).resolve_left same) (kept.trans none)
        · intro earlier
          apply Eq.trans _ kept
          apply rest.2
          rcases earlier with present | outside
          · exact .inl (fun eq => present (kept.symm.trans eq))
          · exact .inr (fun seen => outside (.tail _ seen))
    · rw [ite_eq_right (fun seen => miss ((T.beq_iff _ _).mp seen))]
      have rest := ih (s := s) u
      refine ⟨?_,?_⟩
      · intro member none
        rcases List.mem_cons.mp member with rfl | tail
        · exact False.elim (miss none)
        · exact rest.1 tail none
      · exact fun h => rest.2 (h.imp_right (fun outside seen => outside (.tail _ seen)))

theorem table_closed (u : UniqueKeys d) (xs : List T) (s l : T) (free : Bool) :
    UniqueKeys (prepareVars l free s d xs).2 := by
  induction xs generalizing s d with
  | nil => exact u
  | cons head _ ih =>
    rw [prepareVars]
    split
    · exact ih (s := made s l d head free) (d := seeded d head free) (u.put _ _)
    · exact ih u s

theorem table_member (record : Record st.val l d) (names : ∀ k ∈ xs, Name k)
    (item : k ∈ xs) (miss : getKey d k = absent) (free strict : Bool) :
    ∃ post : St, Hoisted cfg st cx l xs free strict post ∧
      Cell post.val l (prepareVars l free st.val d xs).2 k free Concrete.undef := by
  obtain ⟨end_,_,table,run⟩ := record.hoist (cfg := cfg) (cx := cx) names free strict
  exact ⟨end_,run,⟨table,(table_semantics record.bindings.unique xs st.val l k free).1 item miss⟩⟩

theorem table_kept (cell : Cell st.val l d k bit old) (names : ∀ k ∈ xs, Name k)
    (free strict : Bool) :
    ∃ post : St, Hoisted cfg st cx l xs free strict post ∧
      Cell post.val l (prepareVars l free st.val d xs).2 k bit old := by
  obtain ⟨end_,_,table,run⟩ := cell.hoist (cfg := cfg) (cx := cx) names free strict
  have present := (cell.contains cell.name).mp cell.found
  exact ⟨end_,run,⟨table,((table_semantics cell.bindings.unique xs st.val l k free).2
    (.inl present)).trans cell.value_at⟩⟩

end JsProof.JSCert.Typed.Invariant.Local
