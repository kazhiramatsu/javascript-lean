import Test262ClassicForCountRun
import Test262ClassicForUpdateExact

/-!
The projected constant operand is the live binding on every visit. Immutable declarations reuse the initial cell. Mutable declarations allocate a new address before the first test and before every update. All observed sums lie in the exact binary64 range.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ClassicForCount
open ClassicForCells (Cell)
open ForOf.Lexical (Address Memory num)
open ClassicForUpdate (Exact)

theorem copied (c : Cell) :
    c.copy.fixed = c.fixed ∧ c.copy.value = c.value ∧ c.copy.parent = c.parent := by
  unfold Cell.copy
  split <;> exact ⟨rfl,rfl,rfl⟩

theorem binding (fixed : Bool) (x k : Nat) :
    let c := current fixed x k
    c.fixed = fixed ∧ c.value = num x ∧ c.parent = [] := by
  induction k with
  | zero => exact copied _
  | succ k ih =>
    have step := copied (current fixed x k)
    exact ⟨step.1.trans ih.1,step.2.1.trans ih.2.1,step.2.2.trans ih.2.2⟩

theorem constant (x k : Nat) : current true x k = Cell.start none true (num x) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [current,ih];rfl

theorem distinct (x k : Nat) :
    (current false x k).history.locals.length = k+1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [current,Cell.copy,(binding false x k).1]
    change (current false x k).memory.locals.length = _
    rw [Cell.memory,Memory.bind]
    dsimp only
    rw [List.length_append,ih]
    rfl

theorem read_at (fixed : Bool) (x k : Nat) :
    let c := current fixed x k
    c.capture.invoke c.memory = some (.normal (num x)) ∧
    c.address = some (.iteration (if fixed then 0 else k+1)) := by
  refine ⟨?_,?_⟩
  · rw [ClassicForCells.live,(binding fixed x k).2.1]
  · cases fixed with
    | true => rw [constant];rfl
    | false =>
      change some (Address.iteration (current false x k).history.locals.length) = _
      rw [distinct]
      rfl

/-- Twice the arithmetic series avoids division and truncation. -/
theorem sum_formula (x z k : Nat) :
    total x z k + total x z k + k = k * ((x+z)+(x+z)+k) := by
  induction k with
  | zero => rw [Nat.zero_mul];rfl
  | succ k ih =>
    rw [total,Nat.succ_mul,← Nat.add_assoc ((x+z)+(x+z)) k 1,Nat.mul_add k _ 1,Nat.mul_one]
    have group : (total x z k + (x+(z+k))) + (total x z k + (x+(z+k))) + (k+1) =
        total x z k + total x z k + k + (x+(z+k)+(x+(z+k))+1) := by simp only [Nat.add_comm,Nat.add_assoc,Nat.add_left_comm]
    rw [group,ih]
    simp only [Nat.add_comm,Nat.add_assoc,Nat.add_left_comm]

theorem bound {x z n} (small : x ≤ 1000) (limit : z+n ≤ 1000) :
    total x z n ≤ n*2000 := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    have next := Nat.le_trans (Nat.le_succ (z+n)) limit
    rw [total,Nat.succ_mul]
    exact Nat.add_le_add (ih next) (Nat.add_le_add small next)

theorem precise {x z n} (small : x ≤ 1000) (limit : z+n ≤ 1000)
    (k : Nat) (ok : k ≤ n) : Exact x ∧ Exact (z+k) ∧ Exact (x+(z+k)) ∧ Exact (total x z k) := by
  have lo := Nat.le_trans (Nat.add_le_add_left ok z) limit
  have fits := Nat.le_trans (Nat.le_add_left k z) lo
  have sum := Nat.le_trans (bound small lo) (Nat.mul_le_mul_right 2000 fits)
  exact ⟨Values.Number.natural_exact (Nat.le_trans small (by decide)),
    Values.Number.natural_exact (Nat.le_trans lo (by decide)),
    Values.Number.natural_exact (Nat.le_trans (Nat.add_le_add small lo) (by decide)),
    Values.Number.natural_exact (Nat.le_trans sum (by decide))⟩

end JsProof.Test262.ClassicForCount
