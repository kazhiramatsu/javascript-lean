import ObjectIntlCatalogDisplay
import ObjectStringSeriesUnits

/-!
Count each trip through the three nested inclusive loops. The
cost parameter counts calls to the English name service. Increment
and code conversion use the exact nonnegative Number embedding.
The proof does not materialize a table of 17,576 strings.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Catalogue.Table
open Values (Text Number)
open Strings.Series (Sum Singleton addition single fromCode)

inductive Walk (unit : Nat) (body : Nat → Prop) : Nat → Nat → Prop where
  | done : 90 < i → Walk unit body i 0
  | next : i ≤ 90 → body i → Sum i 1 → Walk unit body (i+1) n →
      Walk unit body i (unit + n)

theorem walks {body} (unit : Nat)
    (ok : ∀ i, 65 ≤ i ∧ i ≤ 90 → body i) : Walk unit body 65 (26*unit) := by
  suffices aux : ∀ n i, 65 ≤ i → i + n = 91 → Walk unit body i (n*unit) from
    aux 26 65 (Nat.le_refl _) rfl
  intro n
  induction n with
  | zero =>
    intro i _ sum91
    rw [Nat.add_zero] at sum91
    subst i
    rw [Nat.zero_mul]
    exact .done (Nat.le_refl _)
  | succ n ih =>
    intro i start sum91
    rw [← Nat.add_assoc] at sum91
    have bound : i+1 ≤ 91 := Nat.le_trans (Nat.add_le_add_right (Nat.le_add_right i n) 1)
      (Nat.le_of_eq sum91)
    rw [Nat.succ_mul,Nat.add_comm]
    refine .next (Nat.le_of_succ_le_succ bound)
      (ok _ ⟨start,Nat.le_of_succ_le_succ bound⟩)
      (addition (Nat.le_trans bound (by decide))) (ih _ (Nat.le.step start) ?_)
    rw [Nat.add_assoc,Nat.add_comm 1,← Nat.add_assoc,sum91]

theorem cost {unit body i n} (ran : Walk unit body i n) (hi : i ≤ 91) :
    n = (91-i)*unit := by
  induction ran with
  | done bound =>
    have same := Nat.le_antisymm hi bound
    rw [same,Nat.sub_self,Nat.zero_mul]
  | @next i n h _ _ _ ih =>
    have eq : 91-i = 91-(i+1)+1 := by
      rw [← Nat.sub_sub,Nat.sub_add_cancel (Nat.le_sub_of_add_le (show 1+i ≤ 91 by
        rw [Nat.add_comm]; exact Nat.succ_le_succ h))]
    rw [ih (Nat.succ_le_succ h),eq,Nat.succ_mul,Nat.add_comm]

def fromThree (i j k : Nat) : Option Text := do
  let a ← fromCode (.ofNat i)
  let b ← fromCode (.ofNat j)
  let c ← fromCode (.ofNat k)
  return a ++ b ++ c

def Probe (xs : List Text) (f : Fields) (i j k : Nat) : Prop :=
  fromThree i j k = some [i,j,k] ∧ Checked xs .currencyCode f [i,j,k]

theorem probe (d : English xs .currencyCode) {i j k}
    (u : 65 ≤ i ∧ i ≤ 90) (v : 65 ≤ j ∧ j ≤ 90) (w : 65 ≤ k ∧ k ≤ 90) :
    Probe xs d.fields i j k := by
  have unit (n : Nat) (h : n ≤ 90) : fromCode (.ofNat n) = some [n] :=
    (single (Nat.lt_of_le_of_lt h (by decide))).2.2.2
  refine ⟨?_,checked d _ ?_⟩
  · rw [fromThree,unit i u.2,unit j v.2,unit k w.2]
    rfl
  · change currency [i,j,k] = true
    rw [currency,Bool.and_eq_true,List.all_cons,Bool.and_eq_true,
      List.all_cons,Bool.and_eq_true,List.all_cons,Bool.and_eq_true]
    exact ⟨rfl,decide_eq_true u,decide_eq_true v,decide_eq_true w,rfl⟩

def Grid (xs : List Text) (fields : Fields) (calls : Nat) :=
  Walk 676 (fun i => Walk 26 (fun j => Walk 1 (Probe xs fields i j) 65 26) 65 676) 65 calls

theorem counted {xs fields n} (ok : Grid xs fields n) : n = 17576 := cost ok (by decide)

def CurrencyChecks (xs : List Text) (d : English xs .currencyCode) :=
  Loop (fun x => ∃ name, identify d.fields .currencyCode x = some (some name)) xs ∧
  Grid xs d.fields 17576

theorem currencies (p : Published .currencies xs) (d : English xs .currencyCode) :
    CurrencyChecks xs d := by
  refine ⟨display (s:=.currencyCode) p d,walks 676 ?_⟩
  intro i a
  refine walks 26 ?_
  intro j b
  exact walks 1 fun k c => probe d a b c

end JsProof.Objects.Intl.Catalogue.Table
