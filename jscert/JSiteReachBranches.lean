import JSiteReachWatch
import JPreservationAllocation

/-!
Two branches from the same initial store allocate the same number in
the environment map. Their records have different kinds. Both branches
satisfy StateOK, and the current definition of Later relates them.
-/
namespace JsProof.JSCert.Typed.Reach
open Concrete Total Total.Heap Invariant
set_option maxRecDepth 18000
set_option maxHeartbeats 125000
set_option backward.match.sparseCases false
set_option Elab.async false

def Branch.before := insertEnv initial 1 (envObj (loc 21) no)
def Branch.after := insertEnv initial 1 (envDecl nilV)

theorem Branch.objectOK : Invariant.Environment initial (envObj (loc 21) no) :=
  .object false (initial_state.builtin (by decide))

theorem Branch.beforeOK : StateOK Branch.before :=
  initial_state.insert_environment allocation_start Branch.objectOK

theorem Branch.afterOK : StateOK Branch.after :=
  initial_state.insert_environment allocation_start (empty_record _)

theorem Branch.aligned {s : T} {n : Nat} (a : Allocation s n) (x y : T) :
    Later (insertEnv s n x) (insertEnv s n y) := by
  obtain ⟨m,e,rfl⟩ := a.layout
  exact ⟨fun _ h => h,fun k h => (bound_put e (index n) y k).mpr ((bound_put e (index n) x k).mp h),
    fun _ h => h⟩

theorem Branch.later : Later Branch.before Branch.after := Branch.aligned allocation_start _ _

theorem Branch.live : Bound (Branch.before.atN 1) (index 1) := by
  have bound {s : T} {n : Nat} (a : Allocation s n) (x : T) :
      Bound ((insertEnv s n x).atN 1) (index n) := by
    obtain ⟨_,e,rfl⟩ := a.layout
    exact (bound_put e _ _ _).mpr (.inl rfl)
  exact bound allocation_start _

theorem Branch.changed : ¬ Editing (Watch.all Branch.before) Branch.after := by
  intro claims
  have before : getKey (Branch.before.atN 1) (index 1) = envObj (loc 21) no :=
    (allocation_start.env_alloc nilV _).2.2.1
  have after : getKey (Branch.after.atN 1) (index 1) = envDecl nilV :=
    (allocation_start.env_alloc nilV _).2.2.1
  have bad := after.symm.trans (claims.link Branch.live before)
  exact (by decide : "env_record_decl" ≠ "env_record_object") (congrArg T.tag bad)

theorem Branch.typedBefore : Has .t_state Branch.before := by
  have h := (F.lexical_env_alloc_object_4 F.state_initial_0 F.nil_0
    (⟨loc 21,.objectId 21⟩ : E .t_object_loc) F.false_0).property
  change Has (.pair (.seq .t_env_loc) .t_state)
    (op {} "lexical_env_alloc_object" [F.state_initial_0.val,nilV,loc 21,no]) at h
  rw [state_projection,compute_eq (v:=allocEnv initial nilV (envObj (loc 21) no)) r307
      (by simp [initial_state.clean,nilV,atom,loc,no,flag,T.ok]) rfl,
    (allocation_start.env_alloc nilV _).1] at h
  exact Has.second h

theorem Branch.typedAfter : Has .t_state Branch.after := by
  have h := (F.lexical_env_alloc_decl_2 F.state_initial_0 F.nil_0).property
  change Has (.pair (.seq .t_env_loc) .t_state)
    (op {} "lexical_env_alloc_decl" [F.state_initial_0.val,nilV]) at h
  rw [state_projection,compute_eq (v:=allocEnv initial nilV (envDecl nilV)) r306
      (by simp [initial_state.clean,nilV,atom,T.ok]) rfl,
    (allocation_start.env_alloc nilV _).1] at h
  exact Has.second h

def Branch.left : State := ⟨Branch.before,Branch.typedBefore⟩
def Branch.right : State := ⟨Branch.after,Branch.typedAfter⟩

end JsProof.JSCert.Typed.Reach
