import Test262WhileGuardLaws
import Test262ClassicForLabelTarget
import Test262ClassicForUpdateExact

/-!
A labelled block surrounds an always-true while or do-while. The if updates its empty break to undefined, so the postfix result cannot fill that break. Neither throw is reached. A rank argument proves the exact guard count for every positive distance.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.WhileLabel
open WhileLoop (Order Code Execution)
open ForOf (Exit Scalar)
open ClassicFor (Countdown Final)
open ClassicForLabel (discharge)
open JsProof.Values (Number)
open ClassicForUpdate (Exact)

def transfer := Exit.stop (some "woohoo") none

def appendError : Exit → Exit
  | .normal _ => .raised (.test none)
  | e => e

def body (cut i : Nat) : Exit × Nat :=
  let outcome : Exit := if i + 1 = cut then appendError transfer else .normal none
  let fromIf := outcome.fill (some .undef)
  (fromIf.fill (some (.num i)),i + 1)

def counter (cut : Nat) : Code Nat :=
  ⟨fun s => (.ok (.primitive (.flag true)),s),body cut⟩

def destination (cut : Nat) : Final Nat :=
  ⟨.body,.stop (some "woohoo") (some .undef),cut⟩

def Rank (cut remaining : Nat) (_ : Scalar) (i : Nat) := i+1+remaining = cut

theorem countdown (cut : Nat) :
    Countdown (counter cut).machine [] (Rank cut) (destination cut) := by
  constructor
  · intro v i done
    change i+1 = cut at done
    subst cut
    have b : (counter (i+1)).body i = (.stop (some "woohoo") (some .undef),i+1) := by
      change body _ _ = _
      rw [body,ite_eq_left rfl];rfl
    exact .stop (e := .stop (some "woohoo") (some .undef)) (a := .primitive (.flag true))
      (t := i) rfl rfl b rfl
  · intro n v i next
    have ne : i+1 ≠ cut :=
      Nat.ne_of_lt (Nat.lt_of_lt_of_eq (Nat.lt_add_of_pos_right (Nat.succ_pos n)) next)
    have b : (counter cut).body i = (.normal (some .undef),i+1) := by
      change body _ _ = _
      rw [body,ite_eq_right ne];rfl
    have rank : Rank cut n .undef (i+1) := by
      unfold Rank at *
      rw [Nat.succ_add];exact next
    exact ⟨.undef,i+1,.loop (e := .normal (some .undef)) (a := .primitive (.flag true))
      (t := i) (u := i+1) (w := i+1) rfl rfl b rfl rfl rfl,rank⟩

def tests : Order → Nat → Nat
  | .pre,n => n+1
  | .post,n => n

theorem counted (order : Order) {i n cut : Nat} (span : i+1+n = cut) :
    Execution order (counter cut) [] (tests order n) i (destination cut) := by
  have h : Execution .pre (counter cut) [] (n+1) i (destination cut) :=
    WhileLoop.equivalent.mpr ((countdown cut).trace (prior := .undef) (s := i) (count := n) span)
  cases order with
  | pre => exact h
  | post =>
    exact (WhileLoop.shifted (a := .primitive (.flag true)) (s := i) (t := i) rfl rfl).mp h

def labelExit (e : Exit) := discharge (some "woohoo") (appendError e.finish)

theorem skipped (cut : Nat) :
    (destination cut).exit.finish = .stop (some "woohoo") (some .undef) ∧
    labelExit (destination cut).exit = .normal (some .undef) :=
  ⟨rfl,rfl⟩

theorem precise {i cut : Nat} (lt : i < cut) (fit : cut ≤ 2^53) :
    Exact i ∧ Exact (i+1) ∧ Exact cut ∧
    (i+1 = cut ↔ Number.ofNat (i+1) = Number.ofNat cut) := by
  have a : Exact i := Number.natural_exact (Nat.le_trans (Nat.le_of_lt lt) fit)
  have b : Exact (i+1) := Number.natural_exact (Nat.le_trans lt fit)
  have c : Exact cut := Number.natural_exact fit
  refine ⟨a,b,c,fun h => congrArg _ h,?_⟩
  intro eq
  unfold Exact at b c
  rw [eq,c] at b
  exact Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by decide : 0 < 2))
    (congrArg Prod.snd (Option.some.inj b)).symm

end JsProof.Test262.WhileLabel
