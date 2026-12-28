import ObjectArrayWrite
import ObjectArrayCreate

/-!
Increasing sparse stores for an ordinary array over a clean indexed
prototype chain. Each store really uses the array exotic write rule.
No sequence of holes is materialized, even at the largest array index.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Objects.Arrays.Sparse
open Values

open Assign (indexKey lengthKey)

structure Plan where
  proto : Option ObjectId
  index : Nat → Nat
  item : Nat → Value

def Plan.size (p : Plan) : Nat → Nat
  | 0 => 0
  | n+1 => p.index n + 1

def Plan.state (p : Plan) : Nat → Object
  | 0 => build p.proto 0 []
  | n+1 => withLength ((p.state n).put (indexKey (p.index n)) (.fresh (p.item n))) (p.size (n+1)) true

def Valid (p : Plan) (n : Nat) : Prop :=
  ∀ i, i < n → p.size i ≤ p.index i ∧ p.index i < maxLength

structure Built (p : Plan) (n : Nat) : Prop where
  length : lengthOf (p.state n) = some (p.size n,true)
  fits : Fits (p.state n) (p.size n)
  extensible : (p.state n).extensible = true
  prototype : (p.state n).prototype = p.proto
  saved : ∀ i, i < n → p.index i < p.size n ∧
    (p.state n).own (indexKey (p.index i)) = some (.fresh (p.item i))

variable {p : Plan} {n i : Nat}

theorem initial (p : Plan) : Built p 0 := by
  refine ⟨build_length _ _ (by decide : 0 ≤ maxLength),?_,rfl,rfl,?_⟩
  · intro k i d found idx
    change (if k = lengthKey then some (lengthDesc 0 true) else none) = some d at found
    rw [ite_eq_right (index_ne_length idx)] at found
    cases found
  · intro i lt
    cases lt

theorem Built.absent (a : Built p n) (lo : p.size n ≤ i) (hi : i < maxLength) :
    (p.state n).own (indexKey i) = none := by
  cases check : (p.state n).own (indexKey i) with
  | none => rfl
  | some d => exact False.elim (Nat.not_lt.mpr lo (a.fits _ _ _ check (indexKey_parses hi)))

theorem Built.put (a : Built p n) (lo : p.size n ≤ p.index n) (hi : p.index n < maxLength) :
    writeElement (p.state n) (p.size n) true (indexKey (p.index n)) (p.item n) =
      (true,p.state (n+1)) := by
  have yes : (p.state n).replacement (indexKey (p.index n)) (p.item n) =
      some (.fresh (p.item n)) := by
    rw [Object.replacement,a.absent lo hi,a.extensible]
    rfl
  exact write_extend (indexKey_parses hi) lo yes

theorem Built.next (a : Built p n) (lo : p.size n ≤ p.index n) (hi : p.index n < maxLength) :
    Built p (n+1) := by
  have step := a.put lo hi
  have high := eligible_iff.mpr ⟨_,indexKey_parses hi,lo⟩
  have fits := a.fits.write step
  rw [ite_eq_left high,indexKey_parses hi] at fits
  refine ⟨length_read _ _ hi,fits,a.extensible,a.prototype,?_⟩
  intro i lt
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ lt) with same | prior
  · subst i
    refine ⟨Nat.lt_succ_self _,?_⟩
    rw [write_readback step,Object.replacement,a.absent lo hi,a.extensible]
    rfl
  · obtain ⟨less,own⟩ := a.saved i prior
    have below := Nat.lt_of_lt_of_le less lo
    have bounded := Nat.lt_trans below hi
    have ne : indexKey (p.index i) ≠ indexKey (p.index n) :=
      fun eq => Nat.ne_of_lt below (indexKey_injective bounded hi eq)
    exact ⟨Nat.lt_succ_of_lt below,(write_frame ne (indexKey_not_length bounded) step).trans own⟩

theorem Valid.built (ok : Valid p n) : Built p n := by
  induction n with
  | zero => exact initial p
  | succ n ih =>
    obtain ⟨lo,hi⟩ := ok n (Nat.lt_succ_self n)
    exact (ih (fun i lt => ok i (Nat.lt_succ_of_lt lt))).next lo hi

theorem Valid.prefix (ok : Valid p n) (le : i ≤ n) : Valid p i :=
  fun j lt => ok j (Nat.lt_of_lt_of_le lt le)

theorem Valid.write (ok : Valid p n) (lt : i < n) :
    lengthOf (p.state i) = some (p.size i,true) ∧
    writeElement (p.state i) (p.size i) true (indexKey (p.index i)) (p.item i) =
      (true,p.state (i+1)) := by
  obtain ⟨lo,hi⟩ := ok i lt
  have prior := (ok.prefix (Nat.le_of_lt lt)).built
  exact ⟨prior.length,prior.put lo hi⟩

end JsProof.Objects.Arrays.Sparse
