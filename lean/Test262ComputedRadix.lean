import Test262ComputedSyntax

/-!
Binary, octal and hexadecimal literals in the exact nonnegative int32 interval.
The caller excludes an adjacent identifier or digit of another radix.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Classes.WithComputed
open Values Objects

namespace Radix

def base : Char → Option Nat
  | 'b' | 'B' => some 2
  | 'o' | 'O' => some 8
  | 'x' | 'X' => some 16
  | _ => none

def value (c : Char) : Nat :=
  if '0' ≤ c ∧ c ≤ '9' then c.toNat - 48
  else if 'a' ≤ c ∧ c ≤ 'f' then c.toNat - 87
  else if 'A' ≤ c ∧ c ≤ 'F' then c.toNat - 55
  else 16

private def run (b n : Nat) : List Char → Option (Nat × List Char)
  | [] => some (n,[])
  | c :: cs =>
    if value c < b then
      let next := n * b + value c
      if next ≤ limit then run b next cs else none
    else some (n,c :: cs)

def scan (b : Nat) : List Char → Option (Nat × List Char)
  | [] => none
  | c :: cs =>
    if value c < b ∧ value c ≤ limit then run b (value c) cs else none

def endsAt (b : Nat) : List Char → Prop
  | [] => True
  | c :: _ => b ≤ value c

inductive Positional (b : Nat) : Nat → List Char → Nat → Prop
  | done : Positional b n [] n
  | step : value c < b → Positional b (n*b + value c) cs v → Positional b n (c :: cs) v

private theorem run_sound {b n xs out rest} (low : n ≤ limit)
    (ok : run b n xs = some (out,rest)) :
    ∃ used, xs = used ++ rest ∧ Positional b n used out ∧ out ≤ limit ∧ endsAt b rest := by
  induction xs generalizing n with
  | nil =>
    cases ok
    exact ⟨[],rfl,.done,low,True.intro⟩
  | cons c cs ih =>
    rw [run] at ok
    split at ok
    · rename_i good
      dsimp only at ok
      split at ok
      · rename_i next
        obtain ⟨used,parts,digits,bound,last⟩ := ih next ok
        exact ⟨c :: used,congrArg (List.cons c) parts,.step good digits,bound,last⟩
      · cases ok
    · rename_i bad
      cases ok
      exact ⟨[],rfl,.done,low,Nat.le_of_not_lt bad⟩

theorem positional {b xs out rest} (ok : scan b xs = some (out,rest)) :
    ∃ first more, xs = (first :: more) ++ rest ∧ Positional b 0 (first :: more) out ∧
      out ≤ limit ∧ endsAt b rest := by
  cases xs with
  | nil => cases ok
  | cons c cs =>
    rw [scan] at ok
    split at ok
    · rename_i good
      obtain ⟨used,parts,digits,bound,last⟩ := run_sound good.2 ok
      refine ⟨c,used,congrArg (List.cons c) parts,.step good.1 ?_,bound,last⟩
      rw [Nat.zero_mul,Nat.zero_add]
      exact digits
    · cases ok

end Radix

end JsProof.Test262.Classes.WithComputed
