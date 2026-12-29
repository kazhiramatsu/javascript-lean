import ObjectTemporalFullDuration
import NumberPrecision

/-!
A duration field is read from one to twenty decimal digits. The decimal
coefficient passes through the ordinary Number conversion, including the
rounding of long runs such as 2^64 - 1. Fractional tails instead use at
most nine digits and exact scaling to integer nanoseconds.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 4096
namespace JsProof.Objects.Temporal.DurationLiteral
open Values (Number Text)
open ISO (decimal digits fraction Reader)

def integer (n : Nat) : Option Nat := do
  if n ≤ 2^53 then return n
  let some (false,u) := (Number.ofNat n).finiteUnits | none
  let q := u / 2^1074
  guard (u = q * 2^1074)
  return q

theorem number {n q} (ok : integer n = some q) :
    (Number.ofNat n).finiteUnits = some (false,q * 2^1074) := by
  unfold integer at ok
  split at ok
  · cases ok
    exact Number.natural_exact ‹_›
  · split at ok
    · next u h =>
      change (do guard (u = u / 2^1074 * 2^1074)
                 pure (u / 2^1074)) = some q at ok
      simp only [guard] at ok
      split at ok
      · cases ok
        exact h.trans (congrArg (fun m => some (false,m)) ‹_›)
      · cases ok
    · cases ok

def tail : Nat → Nat → Reader Nat
  | _,_,[] => none
  | 0,n,u::us => if decimal u then none else some (n,u::us)
  | fuel+1,n,u::us =>
    if decimal u then tail fuel (10*n+(u-48)) us else some (n,u::us)

structure Field where
  value : Nat
  part : Option Nat
  deriving Repr, Lean.ToExpr

def field (xs : Text) : Option (Field × Nat × Text) := do
  let (d,t) ← digits 1 0 xs
  let (n,t) ← tail 19 d t
  let m ← integer n
  let (sub,t) ← match t with
    | 46::_ | 44::_ => do
      let (v,t) ← fraction t
      guard (v < 1000000000)
      pure (some v,t)
    | _ => some (none,t)
  let u::us := t | none
  return (⟨m,sub⟩,u,us)

def magnitude (negative : Bool) (n : Nat) : Int :=
  if negative then -(n : Int) else n

def clock (neg : Bool) (d : Duration) (ns : Nat) : Duration :=
  let z := magnitude neg
  {d with
    minutes := d.minutes + z (ns / 60000000000)
    seconds := d.seconds + z (ns / 1000000000 % 60)
    milliseconds := z (ns / 1000000 % 1000)
    microseconds := z (ns / 1000 % 1000)
    nanoseconds := z (ns % 1000)}

theorem split_exact (ns : Nat) :
    ns / 60000000000 * 60000000000 + ns / 1000000000 % 60 * 1000000000 +
    ns / 1000000 % 1000 * 1000000 + ns / 1000 % 1000 * 1000 + ns % 1000 = ns := by
  change ns / (1000000000*60) * (1000000000*60) + _ + _ + _ + _ = _
  rw [← Nat.div_div_eq_div_mul, Nat.mul_comm 1000000000 60,
    ← Nat.mul_assoc,← Nat.add_mul,Nat.div_add_mod']
  change ns / (1000000*1000) * (1000000*1000) + _ + _ + _ = _
  rw [← Nat.div_div_eq_div_mul, Nat.mul_comm 1000000 1000,
    ← Nat.mul_assoc,← Nat.add_mul,Nat.div_add_mod']
  change ns / (1000*1000) * (1000*1000) + _ + _ = _
  rw [← Nat.div_div_eq_div_mul,← Nat.mul_assoc,← Nat.add_mul,Nat.div_add_mod',Nat.div_add_mod']

end JsProof.Objects.Temporal.DurationLiteral
