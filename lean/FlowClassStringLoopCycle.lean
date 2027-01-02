import FlowClassStringLoopSearch

/-! The two postfix increments run only after a successful test.
    The high bound excludes the next search even at the final unit. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringIndexLoop.WindowFlow
open Objects
open Values (Datum Text Number)
open Flow (Runs)
open Flow.Linear (machine effect sequence fetch expectTrue Confirms)
open StringScripts (World State)
open StringScripts.StringFlow (Code V get get_effect)
open StringCalls.CallFlow (fetch_effect engine models)
open StringSplit.SplitFlow (load)
open Flow.StringPlan (compile)
open StringCalls (ops)
open StringCalls.LoopFlow (obtainMethod applied)
open Strings.Series (Generated Sum Singleton units answer fromCode)
variable {s q : Text} {p : Program} {k n i : Nat}

def cycle (p : Program) (i k : Nat) : Nat → Code Unit
  | 0 => if (Number.ofNat i).lt (.ofNat p.high) then .blocked "iteration bound" else .done ()
  | n+1 =>
    if (Number.ofNat i).lt (.ofNat p.high) then
      (test p i k).bind fun _ =>
      (add i 1).bind fun next =>
      (add k 1).bind fun offset =>
        cycle p next offset n
    else .done ()

theorem cycle_iff {t} (valid : Valid p) (extent : k + n = p.count) :
    Runs machine (cycle p (p.low+k) k n) (heap p.subject) () t ↔
    Iterations p k ∧ t = heap p.subject := by
  induction n generalizing k with
  | zero =>
    have endAt : k = p.count := extent
    have stop : (Number.ofNat (p.low+k)).lt (.ofNat p.high) = false := by
      rw [endAt,valid.guard (Nat.le_refl _),decide_eq_false (Nat.lt_irrefl _)]
    rw [cycle,stop]
    constructor
    · intro ok; cases ok; exact ⟨.done stop,rfl⟩
    rintro ⟨_,rfl⟩; exact .done
  | succ n ih =>
    have inside : k < p.count := by
      rw [← extent]; exact Nat.lt_add_of_pos_right (Nat.zero_lt_succ n)
    have proceed : (Number.ofNat (p.low+k)).lt (.ofNat p.high) = true :=
      (valid.guard (Nat.le_of_lt inside)).trans (decide_eq_true inside)
    have next := ih (k:=k+1) (by rw [Nat.add_right_comm k 1 n]; exact extent)
    obtain ⟨incA,sumA⟩ := add_exact (counter_bound valid inside).1 (heap p.subject)
    obtain ⟨incB,sumB⟩ := add_exact (counter_bound valid inside).2 (heap p.subject)
    rw [cycle,ite_eq_left proceed,Runs.bind_iff]
    constructor
    · rintro ⟨_,_,visited,rest⟩
      obtain ⟨seen,rfl⟩ := (test_iff valid inside).mp visited
      obtain ⟨_,_,code,more⟩ := Runs.bind_iff.mp rest
      obtain ⟨rfl,rfl⟩ := StringCalls.LoopFlow.fixed code incA
      obtain ⟨_,_,step,last⟩ := Runs.bind_iff.mp more
      obtain ⟨rfl,rfl⟩ := StringCalls.LoopFlow.fixed step incB
      obtain ⟨tail,eq⟩ := next.mp last
      exact ⟨.next proceed seen sumA sumB tail,eq⟩
    rintro ⟨steps,eq⟩
    cases steps with
    | done no => rw [proceed] at no; cases no
    | next _ seen _ _ tail =>
      exact ⟨_,_,(test_iff valid inside).mpr ⟨seen,rfl⟩,
        .bind incA (.bind incB (next.mpr ⟨tail,eq⟩))⟩

theorem every {t j} (valid : Valid p) (extent : k + n = p.count)
    (ran : Runs machine (cycle p (p.low+k) k n) (heap p.subject) () t)
    (lo : k ≤ j) (hi : j < p.count) : Observed p j :=
  ((cycle_iff valid extent).mp ran).1.atIndex valid lo hi

end JsProof.Test262.StringIndexLoop.WindowFlow
