import FlowClassStringLoopChar

/-! The interval can include negative indices or exceed the receiver
    length. No in-range assumption on either string is required. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringCharLoop.WindowFlow
open Objects
open Values (Datum Text Number)
open Flow (Runs)
open Flow.Linear (machine effect sequence fetch expectTrue Confirms)
open StringScripts (World State)
open StringScripts.StringFlow (Code V get get_effect)
open StringCalls.CallFlow (fetch_effect engine models)
open StringSplit.SplitFlow (load)
open Flow.StringPlan (compile)
open StringCalls (initial)
open StringCalls.LoopFlow (fixed)
variable {x y : Text} {i hi : Int} {t : World} {n : Nat}

def walk (x y : Text) (hi i : Int) : Nat → Code Unit
  | 0 => if (Number.ofInt i).lt (.ofInt hi) then .blocked "counter bound" else .done ()
  | n+1 =>
    if (Number.ofInt i).lt (.ofInt hi) then
      (test x y i).bind fun _ =>
      (addOne i).bind fun j =>
      walk x y hi j n
    else .done ()

theorem walk_iff (l : Strings.allowed x = true) (r : Strings.allowed y = true)
    (bound : i.natAbs+n ≤ 2^53) (stop : hi.natAbs ≤ 2^53) (extent : i+n = hi) :
    Runs machine (walk x y hi i n) initial () t ↔ Iterations x y hi i n ∧ t = initial := by
  induction n generalizing i with
  | zero =>
    rw [Int.natCast_zero,Int.add_zero] at extent
    subst i
    have done := (Number.int_lt stop stop).trans (decide_eq_false (Int.lt_irrefl _))
    rw [walk,done]
    constructor
    · intro ok; cases ok; exact ⟨.done done,rfl⟩
    rintro ⟨_,rfl⟩; exact .done
  | succ n ih =>
    have small : i.natAbs ≤ 2^53 := Nat.le_trans (Nat.le_add_right ..) bound
    have rest : (i+1).natAbs+n ≤ 2^53 := by
      apply Nat.le_trans (Nat.add_le_add_right (Int.natAbs_add_le i 1) n)
      rw [Int.natAbs_one,Nat.add_right_comm]
      exact bound
    have next := Nat.le_trans (Nat.le_add_right ..) rest
    have last : i+1+(n:Int) = hi := by
      rw [Int.natCast_succ] at extent
      rw [Int.add_right_comm,Int.add_assoc]; exact extent
    have before : i < hi := by
      rw [← extent]
      exact Int.lt_add_of_pos_right i (Int.natCast_pos.mpr (Nat.zero_lt_succ n))
    have more := (Number.int_lt small stop).trans (decide_eq_true before)
    obtain ⟨advanced,inc⟩ := add_one small next
    rw [walk,ite_eq_left more,Runs.bind_iff]
    constructor
    · rintro ⟨_,_,seen,tail⟩
      obtain ⟨tested,rfl⟩ := (test_iff l r small next).mp seen
      obtain ⟨_,_,step,run⟩ := Runs.bind_iff.mp tail
      obtain ⟨rfl,rfl⟩ := fixed step advanced
      obtain ⟨iter,eq⟩ := (ih rest last).mp run
      exact ⟨.next more tested inc iter,eq⟩
    rintro ⟨iter,eq⟩
    cases iter with
    | next _ hit _ steps =>
      exact ⟨_,_,(test_iff l r small next).mpr ⟨hit,rfl⟩,
        .bind advanced ((ih rest last).mpr ⟨steps,eq⟩)⟩

theorem window_eq (l : Strings.allowed x = true) (r : Strings.allowed y = true)
    (bound : i.natAbs+n ≤ 2^53) (stop : hi.natAbs ≤ 2^53) (extent : i+n = hi) :
    Runs machine (walk x y hi i n) initial () t ↔ window x y i n = true ∧ t = initial := by
  rw [walk_iff l r bound stop extent,window_iff l r bound stop extent]

end JsProof.Test262.StringCharLoop.WindowFlow
