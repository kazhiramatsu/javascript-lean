import Test262AsyncPatternThrowPrepare

/-!
A next request after assertion may only probe an already completed
synchronous generator. Read every asserted counter from the actual
global environment at the failed binding, with the outer scope restored.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.AsyncPatternThrow
open Destructuring (Cell global)

def completedCell : Option Cell → Bool
  | some (.generator none) => true
  | _ => false

theorem completedCell_iff (c : Option Cell) :
    completedCell c = true ↔ c = some (.generator none) := by
  cases c with
  | none => constructor <;> intro h <;> cases h
  | some item =>
    cases item with
    | generator pending =>
      cases pending
      · exact ⟨fun _ => rfl,fun _ => rfl⟩
      · constructor <;> intro h <;> cases h
    | _ => constructor <;> intro h <;> cases h

def Completed (s : Store) (x : String) : Prop :=
  ∃ id, global s x = some (.obj id) ∧ Destructuring.lookup id s.heap = some (.generator none)

def completed (s : Store) (x : String) : Bool :=
  match global s x with
  | some (.obj id) => completedCell (Destructuring.lookup id s.heap)
  | _ => false

theorem completed_iff (s : Store) (x : String) :
    completed s x = true ↔ Completed s x := by
  rw [completed,Completed]
  constructor
  · cases val : global s x with
    | none => intro bad; cases bad
    | some v =>
      cases v with
      | obj id => exact fun isDone => ⟨id,rfl,(completedCell_iff _).mp isDone⟩
      | _ => intro bad; cases bad
  · rintro ⟨id,get,ok⟩
    rw [get]
    exact (completedCell_iff _).mpr ok

def checkProbe (s : Store) : Option String → Bool
  | none => true
  | some x => completed s x

theorem probe_iff (s : Store) (name : Option String) :
    checkProbe s name = true ↔ ∀ x, name = some x → Completed s x := by
  cases name with
  | none => exact ⟨fun _ _ bad => (nomatch bad),fun _ => rfl⟩
  | some x =>
    rw [checkProbe,completed_iff]
    exact ⟨fun done _ eq => by cases eq; exact done,fun h => h x rfl⟩

def checkCounters (s : Store) (xs : List Check) : Bool :=
  xs.all fun x => decide (global s x.1 = some (.num x.2))

theorem counters_iff (s : Store) (xs : List Check) :
    checkCounters s xs = true ↔ ∀ x ∈ xs, global s x.1 = some (.num x.2) := by
  unfold checkCounters
  induction xs with
  | nil => exact ⟨fun _ _ h => (nomatch h),fun _ => rfl⟩
  | cons x xs ih =>
    rw [List.all_cons,Bool.and_eq_true,decide_eq_true_eq,ih,List.forall_mem_cons]

structure Observations (p : Program) (s : Store) : Prop where
  closed : ∀ x, p.again = some x → Completed s x
  values : ∀ x ∈ p.checks, global s x.1 = some (.num x.2)

def observe (p : Program) (s : Store) := checkProbe s p.again && checkCounters s p.checks

theorem observe_iff {p : Program} {s : Store} :
    observe p s = true ↔ Observations p s := by
  rw [observe,Bool.and_eq_true,probe_iff,counters_iff]
  exact ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.closed,h.values⟩⟩

end JsProof.Test262.AsyncPatternThrow
