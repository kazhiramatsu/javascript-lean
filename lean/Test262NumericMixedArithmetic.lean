import Test262NumericRadix

/-!
Exact integer witnesses for every intermediate in i + (k0 - k) - 1, the place-value product, cumulative sum and next power. Negative intermediate differences retain the signed integer interpretation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.NumericMixed
open JsProof.Values
open NumericPrefix (Policy)
open NumericSpaces (checks Steps sequence entry)
open NumericRadix (Event signed)

structure Program where
  signedInput : Bool
  even : List Text
  odd : List Text
  deriving Repr, DecidableEq, Lean.ToExpr

def neg (p : Program) (j : Nat) : Bool := p.signedInput && decide (j % 2 ≠ 0)

def mark (p : Program) (j : Nat) : Text :=
  if p.signedInput then if neg p j then [45] else [43] else []

def difference (i j : Nat) : Int := (i:Int)-j
def start (i j : Nat) := (max (2:Int) (difference i j)).toNat

theorem start_spec (i j : Nat) :
    (start i j : Int) = max (2:Int) ((i:Int)-j) ∧ 2 ≤ start i j := by
  have le : 2 ≤ max (2:Int) (difference i j) := by
    rw [Int.max_def]
    split
    next yes => exact yes
    next => exact Int.le_refl _
  have eq := Int.toNat_of_nonneg (Int.le_trans (by decide : (0:Int) ≤ 2) le)
  exact ⟨eq,Int.ofNat_le.mp (eq.symm ▸ le)⟩

def ExactInt (z : Int) :=
  (Number.ofInt z).finiteUnits = some (decide (z < 0),z.natAbs*2^1074)

def ExactNat (n : Nat) :=
  (Number.ofNat n).finiteUnits = some (false,n*2^1074)

def initialOK (i j : Nat) :=
  decide (2 ≤ i ∧ i ≤ 36 ∧ j < 10 ∧ start i j ≤ i ∧ (difference i j).natAbs ≤ 2^53)

theorem initial_exact (ok : initialOK i j = true) :
    ExactInt (difference i j) ∧ ExactNat (start i j) ∧
      (Number.ofInt 2).le (.ofInt (difference i j)) = decide (2 ≤ difference i j) := by
  obtain ⟨_,bound,_,left,exact⟩ := of_decide_eq_true ok
  exact ⟨Number.int_exact exact,
    Number.natural_exact (Nat.le_trans (Nat.le_trans left bound) (by decide)),
    Number.int_le (by decide) exact⟩

def term (i base k : Nat) : Int := (i:Int) + difference base k - 1

structure Store where
  str : Text
  num : Nat
  pow : Nat
  deriving Repr,DecidableEq,Lean.ToExpr

def Store.word (s : Store) (i base k : Nat) : Nat :=
  (term i base k).toNat * s.pow

def Store.advance (s : Store) (u : Text) (i base k : Nat) : Store :=
  ⟨s.str ++ u,s.num + s.word i base k,s.pow * i⟩

def fits (s : Store) (i base k : Nat) :=
  let δ := difference base k
  let t := term i base k
  decide (2 ≤ k ∧ base ≤ k ∧ k ≤ i ∧ i ≤ 36 ∧
    δ.natAbs ≤ 2^53 ∧ ((i:Int) + δ).natAbs ≤ 2^53 ∧ 0 < t ∧ t.natAbs ≤ 2^53 ∧
    s.word i base k ≤ 2^53 ∧ s.num + s.word i base k ≤ 2^53 ∧ s.pow*i ≤ 2^53)

theorem exact_updates (ok : fits s i base k = true) (u : Text) :
    ExactNat k ∧ ExactNat (k%2) ∧ ExactInt (difference base k) ∧
    ExactInt ((i:Int) + difference base k) ∧ ExactInt (term i base k) ∧
    ((term i base k).toNat : Int) = term i base k ∧ ExactNat (s.word i base k) ∧
    ExactNat (s.advance u i base k).num ∧ ExactNat (s.advance u i base k).pow ∧
    ExactNat (k+1) := by
  obtain ⟨_,_,le,hi,d,a,tpos,t,w,total,power⟩ := of_decide_eq_true ok
  have bound := Nat.le_trans le hi
  exact ⟨Number.natural_exact (Nat.le_trans bound (by decide)),
    Number.natural_exact (Nat.le_trans (Nat.le_of_lt (Nat.mod_lt k (by decide : 0 < 2))) (by decide)),
    Number.int_exact d,Number.int_exact a,Number.int_exact t,Int.toNat_of_nonneg (Int.le_of_lt tpos),
    Number.natural_exact w,Number.natural_exact total,Number.natural_exact power,
    Number.natural_exact (Nat.le_trans (Nat.succ_le_succ bound) (by decide))⟩

end JsProof.Test262.NumericMixed
