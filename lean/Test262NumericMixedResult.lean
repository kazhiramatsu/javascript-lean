import Test262NumericMixedRun

/-!
Expose the last inner state after all loops and compose independent kernel certificates without changing the source predicate.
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

structure Exit where
  value : Datum
  i : Nat
  j : Nat
  k0 : Nat
  k : Nat
  final : Store
  sign : Option Int
  deriving Repr,DecidableEq,Lean.ToExpr

def finish (p : Program) (s : Store) : Exit :=
  ⟨.undef,37,10,start 36 9,37,s,if p.signedInput then some (-1) else none⟩

def Executes (p : Program) (a : Policy) (out : Exit) :=
  ready p = true ∧ All p a ∧ ∃ s, Finished p 36 9 s ∧ out = finish p s

theorem effects (ok : Good p) (assumeExact : Assumes p policy) :
    ∃ out, Executes p policy out ∧ out.value = .undef ∧ out.i = 37 ∧ out.j = 10 ∧
      out.k0 = 27 ∧ out.k = 37 ∧ ExactNat out.final.num ∧ ExactNat out.final.pow ∧
      (event p 36 9 out.final).call.eval policy = some (signed (neg p 9) out.final.num) := by
  obtain ⟨s,f,g⟩ := ok.request (i:=36) (j:=9) (by decide) (by decide) (by decide)
  exact ⟨finish p s,⟨ok.1,calls ok assumeExact,s,f,rfl⟩,rfl,rfl,rfl,rfl,rfl,
    f.counter.2.1,f.counter.2.2,
    Event.observed g (assumeExact _ (by decide) (by decide) _ (by decide) _ f)⟩

theorem unique (a : Executes p policy left) (b : Executes p other right) : left = right := by
  obtain ⟨_,_,s,f,rfl⟩ := a
  obtain ⟨_,_,t,g,rfl⟩ := b
  cases Option.some.inj ((result_iff.mpr f).symm.trans (result_iff.mpr g))
  rfl

theorem chunks (f : Nat → Bool) (i m n : Nat) :
    checks f i m = true → checks f (i+m) n = true → checks f i (m+n) = true := by
  intro l r
  rw [NumericSpaces.checks_iff] at l r ⊢
  rw [← Nat.add_assoc]
  intro j lo hi
  cases Nat.lt_or_ge j (i+m) with
  | inl h => exact l j lo h
  | inr h => exact r j h hi

def part (p : Program) (i : Nat) := checks (row p) i 5

theorem assembled (seed : ready p = true) (two : part p 2 = true)
    (seven : part p 7 = true) (twelve : part p 12 = true) (seventeen : part p 17 = true)
    (twentytwo : part p 22 = true) (twentyseven : part p 27 = true)
    (thirtytwo : part p 32 = true) : approved p = true := by
  rw [approved,Bool.and_eq_true]
  exact ⟨seed,chunks _ 2 5 30 two (chunks _ 7 5 25 seven (chunks _ 12 5 20 twelve
    (chunks _ 17 5 15 seventeen (chunks _ 22 5 10 twentytwo
      (chunks _ 27 5 5 twentyseven thirtytwo)))))⟩

end JsProof.Test262.NumericMixed
