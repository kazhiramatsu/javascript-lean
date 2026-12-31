import Test262DateOffsetGridAt

/-! Cache priming deliberately uses the unscaled constant as modulus,
even though all input timestamps have already been scaled. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option maxHeartbeats 2000000
namespace JsProof.Test262.DateOffsetGrid
open Objects Dates
open Dates.OffsetQuery (zero millis Visit)
open Dates.VisitLoop (Action Exact Total Loop)
open Dates.VisitLoop (Then Done)
variable {S : Type}

def opposite (t : Nat) := (t + maximum / 2) % maximum

theorem opposite_safe (h : t ≤ largest) :
    t + maximum / 2 ≤ 9007199254740991 ∧ opposite t ≤ largest :=
  ⟨Nat.le_trans (Nat.add_le_add h (by decide : maximum / 2 ≤ maximum)) limits.2.2.1,
    Nat.le_trans (Nat.le_of_lt (Nat.mod_lt _ (by decide : 0 < maximum))) limits.1⟩

def clear (t : Nat) := [0,maximum,opposite t,t,opposite t,t]

theorem bounded_cons (h : n ≤ cap) (k : Bounded cap xs) :
    Bounded cap (n::xs) := by
  intro x mem
  cases mem with
  | head => exact h
  | tail _ m => exact k _ m

theorem clear_safe (h : t ≤ largest) : Bounded largest (clear t) := by
  have a := (opposite_safe h).2
  exact bounded_cons (Nat.zero_le _) (bounded_cons limits.1 (bounded_cons a
    (bounded_cons h (bounded_cons a (bounded_cons h (by intro _ m;cases m))))))

def query (o : Object) (n : Nat) : Action S := fun w t d c =>
  Visit o n w (offset n) t ∧ d = 1 ∧ c = 0

theorem query_exact (o : Object) (h : n ≤ largest) :
    Exact (S:=S) (query o n) 1 0 := by
  constructor
  · intro w
    exact ⟨_,OffsetQuery.visit w o (Nat.le_trans h limits.2.1),rfl,rfl⟩
  · intro w t d c run
    exact ⟨run.2.1,run.2.2,run.1.preserved⟩

def observe (o : Object) : List Nat → Action S
  | [] => Done
  | x::xs => Then (query o x) (observe o xs)

theorem measured (o : Object) (h : Bounded largest xs) :
    Exact (S:=S) (observe o xs) xs.length 0 := by
  induction xs with
  | nil => exact VisitLoop.done
  | cons x xs ih =>
    have first := query_exact (S:=S) o (h x (.head _))
    have tail := ih fun n m => h n (.tail _ m)
    have both := first.then_do tail
    rw [Nat.add_comm 1] at both
    exact both

def purge (o : Object) (i : Nat) : Action S := observe o (clear (timestamp i))

theorem purge_exact (o : Object) (hi : i < size) :
    Exact (S:=S) (purge o i) 6 0 :=
  measured o (clear_safe (selected hi).2.1)

def baseline (o : Object) (i : Nat) : Action S :=
  Then (purge o i) (query o (timestamp i))

theorem baseline_exact (o : Object) (hi : i < size) :
    Exact (S:=S) (baseline o i) 7 0 :=
  (purge_exact o hi).then_do (query_exact o (selected hi).2.1)

def mapAll (o : Object) : Action S := Loop (baseline o) 0 size

theorem map_exact (o : Object) : Exact (S:=S) (mapAll o) (size*7) (size*0) :=
  VisitLoop.loop (fun _ _ hi => baseline_exact o (by rw [Nat.zero_add] at hi;exact hi))

end JsProof.Test262.DateOffsetGrid
