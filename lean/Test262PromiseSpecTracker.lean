import Test262PromiseRepresentation

/-!
Ordered reaction delivery and unordered host rejection tracking are
different obligations. A last-entry move preserves the latter. Reporting
only the first reason can still distinguish the two layouts.
-/

set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.PromiseSpec
open Async (Outcome Job Promise State)
open AsyncEdge (Driver World)
variable {K D : Type}

/-- A constant-time deletion in an indexed vector fills the vacated
slot with the final entry. The rules describe vector contents and the
selected slot. They make no claim about a particular allocator or index. -/
inductive Delete : List Nat → Nat → List Nat → Prop
  | absent {xs i} : i ∉ xs → Delete xs i xs
  | last (xs : List Nat) (i : Nat) : Delete (xs ++ [i]) i xs
  | move (xs ys : List Nat) (i tail : Nat) :
      Delete (xs ++ i :: (ys ++ [tail])) i (xs ++ tail :: ys)

variable {xs ys : List Nat} {i : Nat}

theorem Delete.contents (h : Delete xs i ys) :
    (i ∉ xs ∧ ys = xs) ∨ xs.Perm (i :: ys) := by
  cases h with
  | absent no => exact .inl ⟨no,rfl⟩
  | last left j => exact .inr List.perm_append_comm
  | move left mid j tail =>
    right
    apply List.perm_middle.trans
    apply List.Perm.cons
    apply List.Perm.append_left
    exact List.perm_append_comm

theorem reordering (perm : xs.Perm ys) (once : xs.Nodup) : ys.Nodup := by
  induction perm with
  | nil => exact once
  | cons _ perm ih =>
    obtain ⟨no,tail⟩ := List.nodup_cons.mp once
    exact List.nodup_cons.mpr ⟨fun hit => no (perm.mem_iff.mpr hit),ih tail⟩
  | swap x y l =>
    obtain ⟨ny,more⟩ := List.nodup_cons.mp once
    obtain ⟨nx,rest⟩ := List.nodup_cons.mp more
    have ny' : y ∉ l := fun h => ny (.tail x h)
    have nx' : x ∉ y :: l := by
      intro hit
      rcases List.mem_cons.mp hit with eq | mem
      · exact ny (List.mem_cons.mpr (.inl eq.symm))
      · exact nx mem
    exact List.nodup_cons.mpr ⟨nx',List.nodup_cons.mpr ⟨ny',rest⟩⟩
  | trans _ _ ih jh => exact jh (ih once)

theorem Delete.unique (h : Delete xs i ys) (once : xs.Nodup) : ys.Nodup := by
  rcases h.contents with ⟨_,eq⟩ | perm
  · rw [eq]
    exact once
  · exact (List.nodup_cons.mp (reordering perm once)).2

theorem Delete.remaining (h : Delete xs i ys) (once : xs.Nodup) (j : Nat) :
    j ∈ ys ↔ j ≠ i ∧ j ∈ xs := by
  rcases h.contents with ⟨no,eq⟩ | perm
  · rw [eq]
    exact ⟨fun hit => ⟨fun same => no (same ▸ hit),hit⟩,fun hit => hit.2⟩
  · have no := (List.nodup_cons.mp (reordering perm once)).1
    rw [perm.mem_iff,List.mem_cons]
    constructor
    · exact fun hit => ⟨fun same => no (same ▸ hit),.inr hit⟩
    · rintro ⟨ne,eq|hit⟩
      · exact False.elim (ne eq)
      · exact hit

theorem Delete.erase (h : Delete xs i ys) (once : xs.Nodup) (j : Nat) :
    j ∈ ys ↔ j ∈ xs.erase i :=
  (h.remaining once j).trans (erase_one once i j).symm

variable {s : Async.State K} {m : Machine K}

theorem Represents.reorder (rep : Represents s m) (perm : s.unhandled.Perm ys) :
    Represents {s with unhandled := ys} m :=
  ⟨rep.valid,rep.count,rep.cells,rep.fifo,reordering perm rep.unique,
    fun i => perm.mem_iff.symm.trans (rep.tracker i)⟩

/-- Register a waiter after settlement. Whether the removed promise
was last, internal, or never tracked, the other identities survive. -/
theorem Represents.delete (rep : Represents s m) {r}
    (settled : m.slot i = some (.settled r)) (k : K) (h : Delete s.unhandled i ys) :
    Represents {s with queue := s.queue ++ [(k,r)], unhandled := ys}
      {m with queue := m.queue ++ [(k,r)], tracked := fun j => j ≠ i ∧ m.tracked j} :=
  ⟨(Action.ready settled k).valid rep.valid,rep.count,rep.cells,
    congrArg (· ++ [(k,r)]) rep.fifo,h.unique rep.unique,
    fun j => (h.remaining rep.unique j).trans (and_congr_right fun _ => rep.tracker j)⟩

/-- A runtime may append fresh reports. This has no effect on the FIFO
of reactions, whose order remains part of the observation. -/
theorem Represents.append_report (rep : Represents s m) {why}
    (pending : m.slot i = some (.pending [])) :
    Represents {s.put i (.settled (.rejected why)) with unhandled := s.unhandled ++ [i]}
      {m.write i (.settled (.rejected why)) with tracked := fun j => j = i ∨ m.tracked j} := by
  have ref := rep.first (r := .rejected why) pending rfl
  have perm : (i :: s.unhandled).Perm (s.unhandled ++ [i]) :=
    List.perm_append_comm (l₁ := [i])
  refine ⟨⟨ref.valid.absent,?_⟩,rep.count,ref.cells,rep.fifo,reordering perm ref.unique,?_⟩
  · intro j old
    apply ref.valid.reason
    exact old.imp (fun e => ⟨e,rfl,rfl⟩) id
  · intro j
    exact perm.mem_iff.symm.trans (List.mem_cons.trans (or_congr Iff.rfl (rep.tracker j)))

end JsProof.Test262.PromiseSpec
