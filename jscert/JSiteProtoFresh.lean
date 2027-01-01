import JSiteProtoInsert

/-!
The ordinary constructor used in the first continuation provides exactly
the allocation prefix needed for the second. Use its proved heap layout
and retain every object and environment that was already live.
-/
namespace JsProof.JSCert.Typed.Invariant.Prototype
open Concrete Total Total.Heap Values Window JsProof.JSCert.Source
set_option maxRecDepth 18000
set_option maxHeartbeats 125000
set_option backward.match.sparseCases false
set_option Elab.async false
attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {s t : State} {l : E .t_object_loc} {p : E .t_value} {i : Nat}
  {o : Objects.Object} {c m : T} {parent : Option Nat} {cfg : Input} {ctx : Typed.Context}
variable {n : Nat} {code : E .t_ext_expr} {out : E .t_out}

def initialBody : Objects.Object := { prototype := some 61 }

theorem allocated (h : WithStmt.Prepared s.val n) :
    HeapReplay.Ready h.store (WithStmt.pointer n) initialBody label nilV := by
  have valid := h.live.clean
  rw [h.read] at valid
  refine ⟨h.final.clean,?_,WithStmt.pointer_clean n,h.read,valid⟩
  obtain ⟨a,b,layout⟩ := (h.alloc.object_step WithStmt.shape).layout
  change 0 < (insertObject s.val n WithStmt.shape).args.length
  rw [layout]
  exact Nat.succ_pos _

theorem updated (h : WithStmt.Prepared s.val n) (val : p.val = edge parent) :
    (update (allocated h) p).val = inserted s.val n parent := by
  rw [write (allocated h) val]
  unfold inserted
  rw [body]
  exact replace_insert h.alloc WithStmt.shape (record {prototype := parent} label nilV)

def result (s : State) (n : Nat) (parent : Option Nat) :=
  normalOut (inserted s.val n parent) (address n)

theorem updated_out (h : WithStmt.Prepared s.val n) (val : p.val = edge parent) :
    (F.out_ter_2 (update (allocated h) p) (WithStmt.pointer n)).val = result s n parent := by
  have resultEq := PropertyRef.out_eq (ready (allocated h) val).state (WithStmt.boxed_value n)
  rw [updated h val] at resultEq
  exact resultEq

structure Post (before : T) (n : Nat) (parent : Option Nat) (after : T) : Prop where
  exact : after = inserted before n parent
  state : StateOK after
  frame : Extends before after
  next : Allocation after (n+1)
  own : getObj after (address n) = shape parent
  edge : slot (getObj after (address n)) "object_proto_" = Prototype.edge parent
  new : ¬ Bound (before.atN 0) (address n)
  different : Prototype.edge parent ≠ address n
  tables : ES5Tables before → ES5Tables after

theorem post (h : WithStmt.Prepared s.val n) (allowed : Available s.val parent) :
    Post s.val n parent (inserted s.val n parent) := by
  have state := h.state.insert_object h.alloc (fresh h.state allowed)
  have own := (h.alloc.object_alloc (shape parent)).2.2.1
  refine ⟨rfl,state,object_frame h.alloc _,h.alloc.object_step _,own,?_,h.alloc.future_object (Nat.le_refl _),
    no_alias h.alloc allowed,?_⟩
  · unfold inserted
    rw [own,body]
    rfl
  · exact fun tables => state.checkTables_iff.mp
      (prepared h.alloc (h.state.checkTables_iff.mpr tables))

theorem stage_valid (h : WithStmt.Prepared s.val n) (val : p.val = edge parent)
    (allowed : Available s.val parent) (context : Context s.val ctx.val) :
    InputOK (stage s ctx (allocated h) p) ∧ OutputOK (stage s ctx (allocated h) p) := by
  refine ⟨entered_stage (allocated h) h.state context h.final h.later (i:=n+65536)
      rfl (val.symm ▸ prior allowed),?_⟩
  apply (final_iff (allocated h) val (i:=n+65536) rfl s ctx).mpr
  rw [updated h val]
  exact (post h allowed).state

end JsProof.JSCert.Typed.Invariant.Prototype
