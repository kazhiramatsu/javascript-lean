import Test262WithScopeTailPause

/-!
The general rules still require every pre-existing surviving string key
and prohibit duplicates. A key deleted before processing is omitted. A
change to an ordinary target relaxes the prescribed order.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.WithScopeTail
open Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open WithScope (Atom Stmt Program Cell Cells World Loop Machine Stack
  step strictEqual Condition Event Place Sink Right)
theorem for_all {xs : List α} {test : α → Bool} {x : α}
    (all : xs.all test = true) (member : x ∈ xs) : test x = true := by
  induction member with
  | head => exact ((Bool.and_eq_true _ _).mp all).1
  | tail _ _ ih => exact ih ((Bool.and_eq_true _ _).mp all).2

theorem missing {x : String} {xs : List String}
    (no : (!(xs.any (fun y => decide (x = y)))) = true) : x ∉ xs := by
  intro hit
  induction hit with
  | head =>
    rw [List.any_cons,decide_eq_true rfl] at no; cases no
  | tail y _ ih =>
    rw [List.any_cons] at no
    cases h : decide (x = y) <;> rw [h] at no
    · exact ih no
    · cases no

theorem unique {keys} (checked : distinct keys = true) : Once keys := by
  induction keys with
  | nil => exact True.intro
  | cons x xs ih =>
    obtain ⟨h,t⟩ := (Bool.and_eq_true _ _).mp checked
    exact ⟨missing h,ih t⟩

theorem Schedule.exactly {p : Plan} {order} (schedule : Schedule p.keys order)
    (x : String) : x ∈ order ↔ x ∈ p.cursor.pending ∧ x ≠ p.deleted := by
  rw [schedule.occurs,Plan.keys,survivors,List.mem_filter,decide_eq_true_eq]

theorem Schedule.omitted {p : Plan} {order} (schedule : Schedule p.keys order) :
    p.deleted ∉ order := by
  intro hit
  exact ((schedule.exactly p.deleted).mp hit).2 rfl

theorem prepared {p : Plan} {c} (h : prepare c = some p) :
    p.cursor = c ∧ Schedule p.keys p.keys ∧ p.keys.isEmpty = false ∧
    ∃ obj, c.state.record c.loop.obj = some obj ∧ obj.role = WithScope.Role.ordinary ∧
      c.loop.version = 0 ∧ obj.version = 1 ∧
      removed c.loop.obj c.state.trace = some p.deleted ∧
      WithScope.Cells.find obj.cells p.deleted = none ∧
      ∀ x, x ∈ p.keys → (WithScope.Cells.find obj.cells x).isSome = true := by
  rw [prepare] at h
  obtain ⟨_,_,h⟩ := unpack h
  obtain ⟨obj,found,h⟩ := unpack h
  obtain ⟨_,ordinary,h⟩ := unpack h
  obtain ⟨_,version,h⟩ := unpack h
  obtain ⟨d,deleted,h⟩ := unpack h
  obtain ⟨_,gone,h⟩ := unpack h
  obtain ⟨_,keys,h⟩ := unpack h
  obtain ⟨_,survive,h⟩ := unpack h
  obtain ⟨ctx,_,h⟩ := unpack h
  cases h
  obtain ⟨start,stop⟩ := (Bool.and_eq_true _ _).mp (guarded version)
  obtain ⟨distinctKeys,nonempty⟩ := (Bool.and_eq_true _ _).mp (guarded keys)
  have absent : WithScope.Cells.find obj.cells d = none := by
    have check := guarded gone
    cases h : WithScope.Cells.find obj.cells d with
    | none => rfl
    | some => rw [h] at check; cases check
  exact ⟨rfl,⟨fun _ => Iff.rfl,unique distinctKeys⟩,Bool.not_eq_true' _ |>.mp nonempty,
    obj,found,of_decide_eq_true (guarded ordinary),Nat.eq_of_beq_eq_true start,
    Nat.eq_of_beq_eq_true stop,deleted,absent,fun x hx =>
      for_all (xs := survivors c d) (x := x)
        (test := fun y => (WithScope.Cells.find obj.cells y).isSome) (guarded survive) hx⟩
end JsProof.Test262.WithScopeTail
