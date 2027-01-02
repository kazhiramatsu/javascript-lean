import FlowClassRegExpUnicodeTrial

/-! The fuel is the exact number of successful increments. The
    final binary64 comparison is still required at exhaustion. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpUnicodeLoop.GuardFlow
open Flow (Runs)
open Flow.Linear (machine effect sequence Confirms expectTrue)
open StringScripts (World)
open StringScripts.StringFlow (Code)
open Values (Text Number)
open Objects.ArraySort (lex)
open RegExpUnicodeError (Extends preserved next start)
variable {h t : World} {s : Text}

variable {b : Body} {n count : Nat}

def cycle (b : Body) (n : Nat) : Nat → Code Unit
  | 0 => (expectTrue (decide (n = b.high+1))).bind fun _ => expectTrue (!(bounded b n))
  | k+1 => (trial b n).bind fun _ => cycle b (n+1) k

theorem sound (known : Extends h) (ran : Runs machine (cycle b n count) h () t) :
    Iterates b h n t ∧ Extends t := by
  induction count generalizing n h with
  | zero =>
    rw [cycle,Runs.bind_iff] at ran
    obtain ⟨_,_,first,second⟩ := ran
    obtain ⟨length,rfl⟩ := (Confirms.test ..).run.mp first
    obtain ⟨stop,rfl⟩ := (Confirms.test ..).run.mp second
    refine ⟨.stop (of_decide_eq_true length) ?_,known⟩
    change bounded b n = false
    cases eq : bounded b n
    · rfl
    rw [eq] at stop
    cases stop
  | succ k ih =>
    rw [cycle,Runs.bind_iff] at ran
    obtain ⟨_,_,first,rest⟩ := ran
    cases (trial_iff known).mp first with
    | skip inc no =>
      obtain ⟨tail,more⟩ := ih known rest
      exact ⟨.skip inc no tail,more⟩
    | check inc yes hit =>
      obtain ⟨tail,more⟩ := ih (preserved known) rest
      exact ⟨.check inc yes hit tail,more⟩

theorem complete (known : Extends h) (ran : Iterates b h n t) :
    ∃ k, n+k = b.high+1 ∧ Runs machine (cycle b n k) h () t := by
  induction ran with
  | stop last no =>
    refine ⟨0,last,?_⟩
    rw [cycle,bounded,no,decide_eq_true last]
    exact .bind .done .done
  | skip inc no _ ih =>
    obtain ⟨k,eq,steps⟩ := ih known
    refine ⟨k+1,?_,.bind ((trial_iff known).mpr (.skip inc no)) steps⟩
    rw [Nat.succ_add] at eq
    exact eq
  | check inc yes hit _ ih =>
    obtain ⟨k,eq,steps⟩ := ih (preserved known)
    refine ⟨k+1,?_,.bind ((trial_iff known).mpr (.check inc yes hit)) steps⟩
    rw [Nat.succ_add] at eq
    exact eq

def Iteration (b : Body) (h : World) (n : Nat) (t : World) :=
  Flow.VM.Trace Flow.Linear.expansion
    (Flow.VM.start (cycle b n (b.high+1-n)) h) (Flow.VM.start (.done ()) t)

theorem cycle_iff (known : Extends h) : Iteration b h n t ↔ Iterates b h n t := by
  rw [Iteration,Flow.VM.execution_iff]
  refine ⟨fun ran => (sound known ran).1,?_⟩
  intro ran
  obtain ⟨k,eq,steps⟩ := complete known ran
  rw [← eq,Nat.add_sub_cancel_left]
  exact steps

theorem split {a d} :
    Runs machine (cycle b n (a+d)) h () t ↔
      ∃ u, Runs machine (Flow.Series.compile (trial b) (List.range' n a)) h () u ∧
        Runs machine (cycle b (n+a) d) u () t := by
  induction a generalizing n h with
  | zero =>
    rw [Nat.zero_add,List.range'_zero]
    constructor
    · exact fun ran => ⟨_,.done,ran⟩
    rintro ⟨_,base,ran⟩
    cases base
    exact ran
  | succ a ih =>
    rw [Nat.succ_add,cycle,Runs.bind_iff,List.range'_succ,Nat.add_succ n a,← Nat.succ_add n a]
    constructor
    · rintro ⟨_,_,one,more⟩
      obtain ⟨u,prior,tail⟩ := ih.mp more
      exact ⟨u,Flow.Series.cons.mpr ⟨_,one,prior⟩,tail⟩
    rintro ⟨u,prior,tail⟩
    obtain ⟨_,one,rest⟩ := Flow.Series.cons.mp prior
    exact ⟨(),_,one,ih.mpr ⟨u,rest,tail⟩⟩

end JsProof.Test262.RegExpUnicodeLoop.GuardFlow
