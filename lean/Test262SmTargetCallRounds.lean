import Test262SmTargetCallArguments

/-!
For every positive safe iteration bound, termination follows from exact binary64 guard and increment steps. No loop is unrolled during replay. Both count and accumulated state changes are consequences of the transition derivation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTargetCall
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)

open SmIntrinsicError (Checked Ready)
open FunctionNew (Store deny)
open TargetSuper (State Build)

open SmIntrinsicError (next)
open TryCatch (World)

open SmSuperSpread (cls)
open ClassBindings (immutable independent)

open SmSuperDispatch (number)

open Values (Number)

-- Reusable exact for-loop traces. Keep an independent iteration
-- counter, the post-increment and the final failed guard.
inductive Rounds {S : Type} (limit : Nat) (effect : Nat → S → S → Prop) :
    Nat → Nat → S → S → Prop
  | stop : (Number.ofNat limit).lt (Number.ofNat limit) = false →
      Rounds limit effect limit 0 s s
  | step : SmClassLoop.Advance i limit → effect i s t →
      Rounds limit effect (i+1) n t u → Rounds limit effect i (n+1) s u

variable {S : Type} {n : Nat} {effect : Nat → S → S → Prop}

theorem execute {valid : S → Prop} (limit : n ≤ 2^53)
    (move : ∀ i s, i < n → valid s → ∃ t, effect i s t ∧ valid t)
    (k : Nat) {i s} (start : i+k = n) (initial : valid s) :
    ∃ t, Rounds n effect i k s t ∧ valid t := by
  induction k generalizing i s with
  | zero =>
    have eq : i = n := start
    rw [eq]
    exact ⟨s,.stop ((Number.natural_lt limit limit).trans (decide_eq_false (Nat.lt_irrefl _))),initial⟩
  | succ k ih =>
    have inc : i+1+k = n := by
      rw [Nat.add_assoc,Nat.add_comm 1];exact start
    have live : i < n := inc ▸ Nat.le_add_right (i+1) k
    obtain ⟨t,ran,ok⟩ := move i s live initial
    obtain ⟨u,tail,final⟩ := ih inc ok
    exact ⟨u,.step (SmClassLoop.advance live limit) ran tail,final⟩

theorem Rounds.count {i k s t} (runs : Rounds n effect i k s t) : i+k = n := by
  induction runs with
  | stop => rfl
  | step _ _ _ ih => rw [Nat.add_assoc,Nat.add_comm 1] at ih;exact ih

theorem Rounds.last {i k s t} (runs : Rounds n effect i k s t) (live : 0 < k) :
    ∃ j u, j+1 = n ∧ effect j u t := by
  induction runs with
  | stop => cases live
  | @step j a b m c plus hit rest ih =>
    cases m with
    | zero => cases rest;exact ⟨j,a,rfl,hit⟩
    | succ m => exact ih (Nat.zero_lt_succ m)

theorem Rounds.linear {i k s t} (runs : Rounds n effect i k s t)
    (size : S → Nat) (width : Nat)
    (advance : ∀ i s t, effect i s t → size t = size s + width) :
    size t = size s + k * width := by
  induction runs with
  | stop => rw [Nat.zero_mul,Nat.add_zero]
  | step _ hit _ ih =>
    rw [ih,advance _ _ _ hit,Nat.succ_mul,Nat.add_assoc,Nat.add_comm width]

end JsProof.Test262.SmTargetCall
