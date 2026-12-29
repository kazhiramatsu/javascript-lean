import ObjectTemporalExactResidual
import Test262Reflexivity

/-!
Regression for the zero-month guard in ISODateSurpasses at
tc39/proposal-temporal b22a34546251139a9782f1bbd898687660b28f00.
Model just the first two exits. The remainder can be any predicate.
This file is not a Test262 source or an additional coverage credit.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 4096
namespace JsProof.Objects.Temporal.Exact.Draft
open Rounding (Civil orient toward)

def probe (back : Bool) (a t : Civil) (years months : Int)
    (rest : Int → Bool) (d : Int) :=
  if past back a t (years * 12) then true else
  if months = 0 then false else rest d

/-- Stop at the last accepted count when the next candidate surpasses. -/
def loop (test : Int → Bool) (sign : Int) : Nat → Int → Option Int
  | 0, _ => none
  | fuel+1, days =>
    if test (days + sign) then some days else loop test sign fuel (days + sign)

theorem never {back : Bool} {a t : Civil} {years : Int}
    (allowed : past back a t (years * 12) = false) (rest : Int → Bool)
    (sign : Int) (fuel : Nat) (days : Int) :
    loop (probe back a t years 0 rest) sign fuel days = none := by
  induction fuel generalizing days with
  | zero => rfl
  | succ k ih =>
    rw [loop]
    have stuck : probe back a t years 0 rest (days + sign) = false := by
      unfold probe
      rw [allowed]
      rfl
    rw [stuck]
    exact ih _

theorem zeroMonths {a b t : Civil} {n : Int} (s : Split a b t n)
    (zero : n.tmod 12 = 0) (rest : Int → Bool) (fuel : Nat) :
    loop (probe (toward a b) a t (n.tdiv 12) (n.tmod 12) rest)
      (orient (toward a b) 1) fuel 0 = none := by
  rw [zero]
  exact never s.years.allowed rest _ _ _

def first : Civil := ⟨⟨2000,1,1⟩,{}⟩
def second : Civil := ⟨⟨2000,1,2⟩,{}⟩

theorem witness (fuel : Nat) :
    loop (probe false first second 0 0
      (pastDay false first.date.epochDays second.date.epochDays)) 1 fuel 0 = none :=
  never (by kernel_rfl) _ _ _ _

theorem forward : calendar false first second = some {days := 1} := by kernel_rfl
theorem backward : calendar false second first = some {days := -1} := by kernel_rfl
theorem leap : calendar false ⟨⟨2000,2,29⟩,{}⟩ ⟨⟨2001,3,1⟩,{}⟩ =
    some {years := 1, days := 1} := by kernel_rfl

end JsProof.Objects.Temporal.Exact.Draft

#print axioms JsProof.Objects.Temporal.Exact.reaches_iff
#print axioms JsProof.Objects.Temporal.Exact.residual
#print axioms JsProof.Objects.Temporal.Exact.Balance.reaches
#print axioms JsProof.Objects.Temporal.Exact.Balance.uniqueDays
#print axioms JsProof.Objects.Temporal.Exact.Balance.nextDay
#print axioms JsProof.Objects.Temporal.Exact.Draft.never
#print axioms JsProof.Objects.Temporal.Exact.Draft.zeroMonths
#print axioms JsProof.Objects.Temporal.Exact.Draft.witness
#print axioms JsProof.Objects.Temporal.Exact.Draft.forward
#print axioms JsProof.Objects.Temporal.Exact.Draft.backward
#print axioms JsProof.Objects.Temporal.Exact.Draft.leap
