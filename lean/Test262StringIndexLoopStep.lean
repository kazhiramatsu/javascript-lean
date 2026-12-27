import Test262StringIndexLoopRealm

/-! A single successful strict guard at a given pair of loop counters.
All Number inputs are in the exactly representable range. The expected
branch is independent of the query and the observed search position. -/
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StringIndexLoop
open Objects
open Values (Text Number)
open Strings.Series (Origin units answer)

structure Program where
  subject : Text
  low : Nat
  high : Nat
  width : Nat
  start : Origin
  miss : Bool
  deriving Lean.ToExpr

def Program.count (p : Program) := p.high-p.low

abbrev Valid (p : Program) :=
  p.subject = units p.low p.subject.length ∧
  p.low + p.subject.length ≤ 65536 ∧ p.low < p.high ∧
  0 < p.width ∧ p.count-1 + p.width ≤ p.subject.length

variable {p : Program} {k : Nat}

theorem Valid.finish (ok : Valid p) : p.low + p.count = p.high :=
  Nat.add_sub_of_le (Nat.le_of_lt ok.2.2.1)

theorem Valid.fits (ok : Valid p) (inside : k < p.count) : k+p.width ≤ p.subject.length :=
  Nat.le_trans (Nat.add_le_add_right (Nat.le_sub_of_add_le (b:=1) inside) _) ok.2.2.2.2

theorem Valid.bounded (ok : Valid p) : p.count ≤ p.subject.length := by
  have positive := Nat.sub_pos_of_lt ok.2.2.1
  have first : p.count-1+1 ≤ p.count-1+p.width :=
    Nat.add_le_add_left ok.2.2.2.1 _
  rw [Nat.sub_add_cancel (show 1 ≤ p.count from positive)] at first
  exact Nat.le_trans first ok.2.2.2.2

theorem Valid.high (ok : Valid p) : p.high ≤ 65536 := by
  rw [← ok.finish]
  exact Nat.le_trans (Nat.add_le_add_left ok.bounded _) ok.2.1

theorem Valid.subject (ok : Valid p) : Text.Representable p.subject :=
  Eq.mpr (congrArg Text.Representable ok.1) (Strings.Series.representable ok.2.1)

theorem Valid.window (ok : Valid p) (inside : k < p.count) :
    p.low+k+p.width ≤ 65536 := by
  rw [Nat.add_assoc]
  exact Nat.le_trans (Nat.add_le_add_left (ok.fits inside) _) ok.2.1

theorem Valid.guard (ok : Valid p) (bound : k ≤ p.count) :
    (Number.ofNat (p.low+k)).lt (.ofNat p.high) = decide (k < p.count) := by
  have small : p.low+k ≤ p.high := by rw [← ok.finish];exact Nat.add_le_add_left bound _
  rw [Number.natural_lt (Strings.Series.exact_bound (Nat.le_trans small ok.high))
    (Strings.Series.exact_bound ok.high)]
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq,decide_eq_true_eq,← ok.finish]
  exact Nat.add_lt_add_iff_left

def Observed (p : Program) (k : Nat) :=
  ∃ q d, Strings.Series.Generated (p.low+k) p.width q ∧
    Invoked p.subject q (p.start.offset k) d ∧ Harness.strict d (answer k p.miss) = true

theorem strict_result (small : k ≤ 65536) (x y : Bool) :
    Harness.strict (answer k x) (answer k y) = true ↔ x = y := by
  have pos := Strings.Series.exact_bound small
  have neg : (Int.negSucc 0).natAbs ≤ 2^53 := by decide
  cases x <;> cases y
  · exact ⟨fun _ => rfl,fun _ => (Number.strict_int_iff (a:=.ofNat k) (b:=.ofNat k)
      pos pos).mpr rfl⟩
  · exact ⟨fun bad => (by cases (Number.strict_int_iff (a:=.ofNat k) (b:=.negSucc 0) pos neg).mp bad),
      fun bad => (by cases bad)⟩
  · exact ⟨fun bad => (by cases (Number.strict_int_iff (a:=.negSucc 0) (b:=.ofNat k) neg pos).mp bad),
      fun bad => (by cases bad)⟩
  · exact ⟨fun _ => rfl,fun _ => (Number.strict_int_iff neg neg).mpr rfl⟩

theorem Valid.call (ok : Valid p) (inside : k < p.count) :
    Invoked p.subject (units (p.low+k) p.width) (p.start.offset k)
      (answer k p.start.misses) := by
  have small : p.subject.length ≤ 65536 := Nat.le_trans (Nat.le_add_left ..) ok.2.1
  have result := Strings.Series.search_result p.low ok.2.2.2.1 (ok.fits inside) small p.start
  rw [ok.1,← result]
  exact invoked (Strings.Series.representable ok.2.1)
    (Strings.Series.representable (ok.window inside)) _

theorem observe_iff (ok : Valid p) (inside : k < p.count) :
    Observed p k ↔ p.start.misses = p.miss := by
  have small := Nat.le_trans (Nat.le_of_lt inside) (Nat.le_trans
    (Nat.le_add_left p.count p.low) (ok.finish.symm ▸ ok.high))
  have check := strict_result small p.start.misses p.miss
  constructor
  · rintro ⟨q,d,gen,hit,eq⟩
    rw [gen.unique] at hit
    have same := Strings.deterministic hit (ok.call inside)
    injection same with result _ _
    injection result with answerEq
    rw [answerEq] at eq
    exact check.mp eq
  · intro eq
    exact ⟨_,_,Strings.Series.generated ok.2.2.2.1 (ok.window inside),
      ok.call inside,check.mpr eq⟩

end JsProof.Test262.StringIndexLoop
