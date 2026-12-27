import Test262ForOfArgumentsFrame

/-!
The last arguments[i] *= 2 can create a new indexed property outside
the iteration range. That write leaves the ordinary length unchanged.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ForOf.Arguments
open Objects.Assign (indexKey lengthKey)
open JsProof.Values

def nan : Atom := .primitive (.number .nan)

/-- Only exact, nonnegative doubling is needed for existing properties.
A missing ordinary index on the initial prototype chain yields undefined,
whose numeric conversion and product are both NaN. -/
def twice : Option Objects.Descriptor → Option Atom
  | none => some nan
  | some (.data (.primitive (.number x)) true true true) => do
    let .natural n := Objects.ArraySearch.truncate x | none
    if n ≤ 2^52 ∧ x = .ofNat n then some (num (n*2)) else none
  | _ => none

theorem exact_product {d v} (ok : twice d = some v) : (d = none ∧ v = nan) ∨
    ∃ n : Nat, n ≤ 2^52 ∧ d = some (.fresh (num n)) ∧ v = num (n*2) ∧
      (Number.ofNat n).finiteUnits = some (false,n*2^1074) ∧
      (Number.ofNat (n*2)).finiteUnits = some (false,n*2^1074*2) := by
  cases d with
  | none => cases ok; exact .inl ⟨rfl,rfl⟩
  | some desc =>
    cases desc with
    | accessor => cases ok
    | data value w e c =>
      cases value with
      | object | symbol => cases ok
      | primitive x =>
        cases x with
        | number x =>
          cases w <;> cases e <;> cases c <;> try contradiction
          rw [twice] at ok
          cases h : Objects.ArraySearch.truncate x with
          | natural n =>
            rw [h] at ok
            dsimp only at ok
            split at ok
            · rename_i okn
              obtain ⟨small,rfl⟩ := okn
              cases ok
              refine .inr ⟨n,small,rfl,rfl,Number.natural_exact (Nat.le_trans small (by decide)),?_⟩
              have bounded : n*2 ≤ 2^53 := Nat.le_trans (Nat.mul_le_mul_right 2 small) (by decide)
              rw [Number.natural_exact bounded,Nat.mul_assoc,Nat.mul_comm 2,← Nat.mul_assoc]
            · cases ok
          | _ => rw [h] at ok; cases ok
        | _ => cases ok

def doubleAt (o : Objects.Object) (i : Nat) : Option Objects.Object :=
  (twice (o.own (indexKey i))).map (write o i)

theorem doubled {o i r} (small : i < Objects.Arrays.maxLength)
    (done : doubleAt o i = some r) :
    r.own lengthKey = o.own lengthKey ∧
      ∃ v, twice (o.own (indexKey i)) = some v ∧ lookup r i = some v := by
  rw [doubleAt] at done
  cases h : twice (o.own (indexKey i)) with
  | none => rw [h] at done; cases done
  | some v =>
    rw [h] at done
    cases done
    exact ⟨write_length small _ _,v,rfl,read_write ..⟩

theorem past_end {o : Objects.Object} {n} (small : n < Objects.Arrays.maxLength)
    (len : o.own lengthKey = some (Objects.Arguments.size n))
    (missing : o.own (indexKey n) = none) :
    ∃ r, doubleAt o n = some r ∧ lookup r n = some nan ∧
      r.own lengthKey = some (Objects.Arguments.size n) := by
  refine ⟨write o n nan,?_,read_write ..,(write_length small _ _).trans len⟩
  rw [doubleAt,missing]
  rfl

end JsProof.Test262.ForOf.Arguments
