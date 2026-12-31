import Test262SmTypedStableEqual
import ObjectCompoundPower

/-!
An interval of sufficient approximations. The conditional result quantifies over all small integral lengths with room for the triple. The exact powers of two provide one satisfying restriction of the exponentiation operation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTypedStable
open Objects
open Values (Number Datum)
open GeneratorMeta (flag key num V unpack repack guarded)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take)
open TypedArrayStates (target targetId)
open TypedArrays (Element Witness)
open TypedColumn (Built Writes Normalized)
open ByteConversions (Column atIndex)
open DataViews (Encoding Update Admits History)
open TypedArrayIndex (Snapshot Valid Classified)
open TypedArrayWrite (fromHeap fromView ElementWrite)
open SmTypedSet (config live bytesOf)
open SmTypedSeries


open Compound.Power (Engine Inputs ExactAt)
open TypedSortStable (cmp grade)

def Length (e : Engine) (i n : Nat) :=
  Inputs 2 i ∧ e (.ofNat 2) (.ofNat i) = .ofNat n ∧
    ArraySearch.toLength (ArraySearch.truncate (e (.ofNat 2) (.ofNat i))) = n

def Window (e : Engine) (lo hi : Nat) :=
  ∀ i, lo ≤ i → i ≤ hi → ∃ k, k+3 ≤ 4096 ∧ Length e i (k+3)

theorem exact_inputs (hi : i ≤ 10) : Inputs 2 i :=
  have small := Nat.le_trans hi (by decide : 10 ≤ 53)
  ⟨Number.natural_exact (by decide),Number.natural_exact (Nat.le_trans small (by decide)),
   Number.natural_exact (Nat.pow_le_pow_right (by decide) small)⟩

theorem aligned {e : Engine} (hi : i ≤ 10) (fit : n ≤ 4096)
    (power : e (.ofNat 2) (.ofNat i) = .ofNat n) : Length e i n :=
  ⟨exact_inputs hi,power,by rw [power];exact ArraySearch.length_nat (Nat.le_trans fit (by decide))⟩

theorem sufficient {e : Engine} (left : 2 ≤ lo) (right : hi ≤ 10)
    (exact : ∀ i, lo ≤ i → i ≤ hi → ExactAt e 2 i) : Window e lo hi := by
  intro i a b
  have upper := Nat.le_trans b right
  have fit := Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) upper)
    (by decide : 2^10 ≤ 4096)
  have lower := Nat.le_trans (by decide : 3 ≤ 2^2)
    (Nat.pow_le_pow_right (by decide) (Nat.le_trans left a))
  refine ⟨2^i-3,?_⟩
  rw [Nat.sub_add_cancel lower]
  exact ⟨fit, aligned upper fit (exact i a b)⟩

def powers : Engine := fun _ b => .ofNat (2 ^ ArraySearch.toLength (ArraySearch.truncate b))

theorem realized (left : 2 ≤ lo) (right : hi ≤ 10) : Window powers lo hi := by
  apply sufficient left right
  intro i _ b
  unfold ExactAt powers
  rw [ArraySearch.length_nat (Nat.le_trans (Nat.le_trans b right) (by decide))]

inductive Loop (e : Engine) (le : Bool) (hi : Nat) : Nat → Nat → Prop where
  | done : hi < i → Loop e le hi i 0
  | next : i ≤ hi → k+3 ≤ 4096 → Length e i (k+3) →
      Result k le s t → Loop e le hi (i+1) count → Loop e le hi i (count+3)

theorem conditional_success {e le} (ready : Window e lo hi) :
    Loop e le hi lo ((hi+1-lo)*3) := by
  suffices ∀ n i, i ≥ lo → hi+1-i = n → Loop e le hi i (n*3) from
    this _ _ (Nat.le_refl _) rfl
  intro n
  induction n with
  | zero =>
    intro i _ eq
    exact .done (Nat.lt_of_succ_le (Nat.sub_eq_zero_iff_le.mp eq))
  | succ n ih =>
    intro i lower eq
    have ok : i ≤ hi := Nat.le_of_lt_succ (Nat.lt_of_not_ge (fun m =>
      Nat.succ_ne_zero n (eq.symm.trans (Nat.sub_eq_zero_of_le m))))
    obtain ⟨k,fit,len⟩ := ready i lower ok
    obtain ⟨s,t,result⟩ := run fit le
    rw [Nat.succ_mul]
    exact .next ok fit len result (ih (i+1) (Nat.le.step lower) (by rw [← Nat.sub_sub, eq, Nat.add_sub_cancel]))

theorem count {e le} (ok : Loop e le hi lo n) : n = (hi+1-lo)*3 := by
  induction ok with
  | done stop => rw [Nat.sub_eq_zero_of_le stop, Nat.zero_mul]
  | next ok _ _ _ _ ih =>
    rw [ih, Nat.add_sub_add_right, Nat.sub_add_comm ok, Nat.succ_mul]

end JsProof.Test262.SmTypedStable
