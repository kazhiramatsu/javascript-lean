import Test262NumberText
import Test262NumberTextRational

/-!
A short certificate of the existing nearest/even shortest representation.
For nonzero finite values check the proposed grid and the next coarser
one. Exclusion on this grid excludes every sublattice via lower_grid.
The proposed text only supplies a hint. Every successful comparison
agrees with the original spelling and round-trips bit-exactly up to ±0.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096
set_option maxRecDepth 8000
namespace JsProof.Test262.NumberText.Witness
open Values Values.Binary64

variable {m b p c : Nat}

theorem certified (positive : 0 < p) (small : p ≤ b)
    (atGrid : choose m (10^p) = some c)
    (missed : p < b → choose m (10^(p+1)) = none) :
    search m b = ⟨c,p⟩ := by
  induction b with
  | zero => exact False.elim (Nat.not_le_of_gt positive small)
  | succ b ih =>
    rw [search_step]
    rcases Nat.eq_or_lt_of_le small with rfl | lt
    · rw [atGrid];rfl
    · have reject := (choose_none (ten_pos _)).mp (missed lt)
      have skip : choose m (10^(b+1)) = none :=
        (choose_none (ten_pos _)).mpr (fun _ h => reject _ (lower_grid lt h))
      rw [skip]
      exact ih (Nat.le_of_lt_succ lt) (fun _ => missed lt)

def agrees (m b : Nat) (q : Pair) : Bool :=
  decide (0 < q.power ∧ q.power ≤ b) &&
    decide (choose m (10^q.power) = some q.coefficient) &&
    (decide (q.power = b) || decide (choose m (10^(q.power+1)) = none))

theorem same {q : Pair} (yes : agrees m b q = true) : search m b = q := by
  rw [agrees,Bool.and_eq_true,Bool.and_eq_true,Bool.or_eq_true] at yes
  obtain ⟨positive,small⟩ := of_decide_eq_true yes.1.1
  refine certified positive small (of_decide_eq_true yes.1.2) ?_
  intro lt
  rcases yes.2 with last | miss
  · exact False.elim (Nat.ne_of_lt lt (of_decide_eq_true last))
  · exact of_decide_eq_true miss

def trim (c : Nat) (e : Int) : Nat → Nat × Int
  | 0 => (c,e)
  | k+1 => if c % 10 = 0 then trim (c/10) (e+1) k else (c,e)

def hint (b : Nat) (s : Text) : Option Pair := do
  let .decimal _ c e ← NumericText.decimal s | none
  let (d,f) := trim c e s.length
  let q := (f+1074).toNat
  if q ≤ b then return ⟨d,q⟩
  return ⟨d*10,q-1⟩

def finite (m : Nat) (neg : Bool) (s : Text) : Bool :=
  let b := order (exactValue m)
  match hint b s with
  | none => false
  | some q => agrees m b q && decide (signed neg (layout q.normalize) = s)

def check (n : Number) (s : Text) : Bool :=
  match n with
  | .nan => decide (spelling n = s)
  | .signed neg m =>
    if m.val = 0 ∨ m.val = infinity then decide (spelling n = s)
    else finite m.val neg s

theorem positive {neg : Bool} {s : Text} (yes : finite m neg s = true) :
    signed neg (layout (shortest m)) = s := by
  unfold finite at yes
  dsimp only at yes
  cases proposed : hint (order (exactValue m)) s with
  | none => rw [proposed] at yes;cases yes
  | some q =>
    rw [proposed] at yes
    obtain ⟨verified,eq⟩ := Bool.and_eq_true_iff.mp yes
    rw [shortest,same verified]
    exact of_decide_eq_true eq

theorem checked {n : Number} {s : Text} (yes : check n s = true) : spelling n = s := by
  cases n with
  | nan => exact of_decide_eq_true yes
  | signed neg m =>
    rw [check] at yes
    split at yes
    · exact of_decide_eq_true yes
    · next no =>
      have first : m.val ≠ 0 := fun e => no (.inl e)
      have last : m.val ≠ infinity := fun e => no (.inr e)
      rw [spelling,ite_eq_right first,ite_eq_right last]
      exact positive yes

def accepts (n : Number) (s : Text) :=
  check n s && decide (NumericText.toNumber s = some (canonical n))

theorem rendered {n s} (ok : accepts n s = true) : render n = some s := by
  obtain ⟨chosen,parsed⟩ := Bool.and_eq_true_iff.mp ok
  exact render_iff.mpr ⟨checked chosen,of_decide_eq_true parsed⟩

theorem finite_shortest {neg : Bool} {bits : Fin (infinity+1)} {s : Text}
    (pos : 0 < bits.val) (regular : bits.val < infinity)
    (ok : accepts (.signed neg bits) s = true) :
    ∃ q, ShortestDecimal bits.val q ∧ s = signed neg (layout q) := by
  have eq := (render_iff.mp (rendered ok)).1
  rw [spelling,ite_eq_right (Nat.ne_of_gt pos),ite_eq_right (Nat.ne_of_lt regular)] at eq
  exact ⟨_,shortest_decimal pos regular,eq.symm⟩

end JsProof.Test262.NumberText.Witness
