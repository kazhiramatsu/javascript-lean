import Test262RegExpNestArray

/-! The final array assertions use ordinary reads with the actual
receiver. The last loop checks the bound on every turn. The first
length comparison alone decides this restricted equality problem. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpNest
open Objects
open Values (Text Number)
open Objects.RegExpNest (Observed Dense value zero metadata captures fields)
open StringScripts (World getter)
open RegExpUnit (indexKey inputKey)
open RegExpSweep (num)

def Read (h : World) (j : ObjectId) (k : Key) (v : Objects.Value) :=
  Get getter h j k (.object j) 3 (.normal v,h)

def Same (h : World) (j : ObjectId) (k : Key) (v : Objects.Value) :=
  Read h answer k v ∧ Read h j k v

inductive Comparisons (h : World) (j : ObjectId) (s : Text) (n : Nat) : Nat → Prop
  | done : Read h j Assign.lengthKey (num n) →
      (Number.ofNat n).lt (.ofNat n) = false → Comparisons h j s n n
  | next : Read h j Assign.lengthKey (num n) →
      (Number.ofNat i).lt (.ofNat n) = true → Same h j (Assign.indexKey i) (value s) →
      Increment i → Comparisons h j s n (i+1) → Comparisons h j s n i

structure Compared (h : World) (j : ObjectId) (s : Text) (n : Nat) : Prop where
  length : Same h j Assign.lengthKey (num n)
  index : Same h j indexKey zero
  input : Same h j inputKey (value s)
  each : Comparisons h j s n 0

structure ArraysMatch (s : Text) (n m : Nat) (j : ObjectId) (h : World) : Prop where
  output : ∃ a, h.node answer = some a ∧ Observed s n a
  expected : ∃ b, h.node j = some b ∧ Observed s m b

theorem ArraysMatch.lengths (a : ArraysMatch s n m j h) :
    Read h answer Assign.lengthKey (num n) ∧ Read h j Assign.lengthKey (num m) := by
  obtain ⟨⟨_,atA,left⟩,⟨_,atB,right⟩⟩ := a
  exact ⟨⟨_,.own atA left.length,.data⟩,⟨_,.own atB right.length,.data⟩⟩

theorem ArraysMatch.pair (a : ArraysMatch s n n j h) (lt : i < n) :
    Same h j (Assign.indexKey i) (value s) := by
  obtain ⟨⟨_,atA,left⟩,⟨_,atB,right⟩⟩ := a
  exact ⟨⟨_,.own atA (left.item _ lt),.data⟩,⟨_,.own atB (right.item _ lt),.data⟩⟩

theorem ArraysMatch.comparisons (a : ArraysMatch s n n j h) (safe : n ≤ 2^53)
    (remaining : i+k = n) : Comparisons h j s n i := by
  induction k generalizing i with
  | zero =>
    rw [Nat.add_zero] at remaining
    subst i
    exact .done a.lengths.2
      (by rw [Number.natural_lt safe safe,decide_eq_false (Nat.lt_irrefl _)])
  | succ k ih =>
    have next : i+1+k = n := by rw [Nat.succ_add];exact remaining
    have lt : i < n := Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq next)
    have small := Nat.le_trans lt safe
    exact .next a.lengths.2
      ((Number.natural_lt (Nat.le_of_succ_le small) safe).trans (decide_eq_true lt))
      (a.pair lt) (increment small) (ih next)

theorem ArraysMatch.same (a : ArraysMatch s n n j h) (safe : n ≤ 2^53) : Compared h j s n := by
  refine ⟨a.lengths,?_,?_,a.comparisons safe (Nat.zero_add _)⟩
  · obtain ⟨⟨_,atA,left⟩,⟨_,atB,right⟩⟩ := a
    exact ⟨⟨_,.own atA left.index,.data⟩,⟨_,.own atB right.index,.data⟩⟩
  · obtain ⟨⟨_,atA,left⟩,⟨_,atB,right⟩⟩ := a
    exact ⟨⟨_,.own atA left.input,.data⟩,⟨_,.own atB right.input,.data⟩⟩

def Expected (s : Text) (n m : Nat) (many : Bool) (j : ObjectId) (h : World) :=
  ∃ t o, Construct s m n many j t o ∧ Properties s j o t h ∧ Frame s m j h (metadata s o)

theorem realize (ok : Valid s n) (g many : Bool) :
    ∃ j h, Expected s n (captures g n) many j h ∧
      ArraysMatch s (captures g n+1) (captures many n+1) j h := by
  obtain ⟨j,t,o,made,frame,dense⟩ := constructArray ok (captures g n) many
  obtain ⟨h,written,final⟩ := frame.properties dense
  exact ⟨j,h,⟨t,o,made,written,final⟩,
    ⟨_,final.actualAt,fields s (ok.slots g) _⟩,
    ⟨_,final.expectedAt,dense.fields (ok.slots many)⟩⟩

end JsProof.Test262.RegExpNest
