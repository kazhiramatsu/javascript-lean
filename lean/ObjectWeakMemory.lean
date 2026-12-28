import ObjectWeakCells

/-!
ECMA-262 2025 §§9.9.2–3 and 9.10–12. The non-liveness condition
is deliberately weakened to require only exclusion of this agent's
kept objects. Any finite sequence of such masks is admitted. Thus
proofs for a synchronous job do not depend on predicting liveness,
deciding whether to collect, or selecting a deterministic schedule.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Objects.Weak
open Values

inductive Slot where
  | ref (target : Option Value)
  | registry (callback : ObjectId) (cells : List Cell)

structure Memory where
  lookup : ObjectId → Option Slot := fun _ => none
  kept : List Value := []

def put (s : Memory) (i : ObjectId) (q : Slot) : Memory :=
  {s with lookup := fun j => if j = i then some q else s.lookup j}

def keep (s : Memory) (v : Value) : Memory := {s with kept := s.kept ++ [v]}

def clearKept (s : Memory) : Memory := {s with kept := []}

abbrev Mask := Value → Bool

def Slot.sweep (dead : Mask) : Slot → Slot
  | .ref none => .ref none
  | .ref (some v) => .ref (if dead v then none else some v)
  | .registry f cells => .registry f (cells.map (Cell.clear dead))

def sweep (dead : Mask) (s : Memory) : Memory :=
  {s with lookup := fun i => (s.lookup i).map (Slot.sweep dead)}

def Allowed (s : Memory) (dead : Mask) : Prop := ∀ v, v ∈ s.kept → dead v = false

inductive Collections : Memory → Memory → Prop where
  | none {s} : Collections s s
  | more {s t dead} : Collections s t → Allowed t dead → Collections s (sweep dead t)

inductive Agree (kept : List Value) : Option Slot → Option Slot → Prop where
  | empty : Agree kept none none
  | absent : Agree kept (some (.ref none)) (some (.ref none))
  | retained {v} : v ∈ kept → Agree kept (some (.ref (some v))) (some (.ref (some v)))
  | registry {f xs ys} : xs.map Cell.visible = ys.map Cell.visible →
      Agree kept (some (.registry f xs)) (some (.registry f ys))

structure Link (s t : Memory) : Prop where
  kept : s.kept = t.kept
  slots : ∀ i, Agree s.kept (s.lookup i) (t.lookup i)

variable {s t u : Memory} {i : ObjectId} {q r : Slot} {v : Value} {dead : Mask}

theorem linked_initial : Link {} {} := ⟨rfl,fun _ => .empty⟩

theorem put_here (s : Memory) (i : ObjectId) (q : Slot) : (put s i q).lookup i = some q := by
  rw [put]
  dsimp only
  exact ite_eq_left rfl

theorem put_other (s : Memory) (q : Slot) {j : ObjectId} (other : j ≠ i) :
    (put s i q).lookup j = s.lookup j := by
  rw [put]
  dsimp only
  exact ite_eq_right other

theorem Link.write (h : Link s t) (i : ObjectId) (eq : Agree s.kept (some q) (some r)) :
    Link (put s i q) (put t i r) := by
  refine ⟨h.kept,fun j => ?_⟩
  by_cases same : j = i
  · subst j
    rw [put_here,put_here]
    exact eq
  · rw [put_other _ _ same,put_other _ _ same]
    exact h.slots j

theorem Link.keep (h : Link s t) (v : Value) : Link (Weak.keep s v) (Weak.keep t v) := by
  refine ⟨congrArg (fun xs => xs ++ [v]) h.kept,fun i => ?_⟩
  change Agree (s.kept ++ [v]) (s.lookup i) (t.lookup i)
  have slot := h.slots i
  generalize s.lookup i = a at slot ⊢
  generalize t.lookup i = b at slot ⊢
  cases slot with
  | empty => exact .empty
  | absent => exact .absent
  | retained live => exact .retained (List.mem_append_left _ live)
  | registry eq => exact .registry eq

theorem Link.sweep (h : Link s t) (ok : Allowed t dead) : Link s (Weak.sweep dead t) := by
  refine ⟨h.kept,fun i => ?_⟩
  change Agree _ _ ((t.lookup i).map (Slot.sweep dead))
  have slot := h.slots i
  generalize s.lookup i = a at slot ⊢
  generalize t.lookup i = b at slot ⊢
  cases slot with
  | empty => exact .empty
  | absent => exact .absent
  | retained live =>
    have alive := ok _ (h.kept ▸ live)
    dsimp only [Option.map,Slot.sweep]
    rw [alive]
    exact .retained live
  | registry eq => exact .registry (eq.trans (visible_clear dead _).symm)

theorem Link.collections (h : Link s t) (gc : Collections t u) : Link s u := by
  induction gc with
  | none => exact h
  | more _ ok ih => exact ih.sweep ok

theorem collected_kept (slot : s.lookup i = some (.ref (some v))) (live : v ∈ s.kept)
    (gc : Collections s t) : t.lookup i = some (.ref (some v)) ∧ v ∈ t.kept := by
  induction gc with
  | none => exact ⟨slot,live⟩
  | more _ ok ih =>
    obtain ⟨target,still⟩ := ih
    refine ⟨?_,still⟩
    rw [sweep]
    dsimp only
    rw [target]
    dsimp only [Option.map,Slot.sweep]
    rw [ok _ still]
    rfl

theorem unkept (slot : s.lookup i = some (.ref (some v))) (gone : dead v = true) :
    Allowed (clearKept s) dead ∧ (sweep dead (clearKept s)).lookup i = some (.ref none) := by
  refine ⟨fun _ h => (by cases h),?_⟩
  dsimp only [sweep,clearKept]
  rw [slot]
  dsimp only [Option.map,Slot.sweep]
  rw [gone]
  rfl

end JsProof.Objects.Weak
