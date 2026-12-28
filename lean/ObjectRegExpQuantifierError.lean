import ObjectRegExpClassRange
import TestNegativeRegExp

/-! QuantifierPrefix must have a preceding unquantified atom. The
single optional lazy mark is consumed before checking for a second
prefix. Malformed braces that Annex B can treat as literals do not
constitute evidence for a missing operand. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpFault
open Test262.RegExpSyntax (Chars natural)
open Test262.Negative.RegExp (Claim Permitted)

structure Limits where
  lo : Nat
  hi : Option Nat
  deriving Repr, DecidableEq

def bounds (xs : Chars) : Option (Limits × Chars) := do
  let (n,tail) ← natural xs
  match tail with
  | '}' :: rest => return (⟨n,some n⟩,rest)
  | ',' :: '}' :: rest => return (⟨n,none⟩,rest)
  | ',' :: more =>
    let (m,'}' :: rest) ← natural more | none
    return (⟨n,some m⟩,rest)
  | _ => none

def marker : Chars → Option (Limits × Chars)
  | '*' :: xs => some (⟨0,none⟩,xs)
  | '+' :: xs => some (⟨1,none⟩,xs)
  | '?' :: xs => some (⟨0,some 1⟩,xs)
  | '{' :: xs => bounds xs
  | _ => none

def lazyTail : Chars → Chars
  | '?' :: tail => tail
  | xs => xs

def plain (c : Char) :=
  ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z') || ('0' ≤ c && c ≤ '9') || c == '.'

inductive QuantifierError : Chars → Claim → Prop where
  | missing : marker cs = some (q,rest) → QuantifierError cs .missingOperand
  | reversed : plain c = true → marker cs = some (⟨a,some b⟩,rest) → b < a →
      QuantifierError (c :: cs) (.bounds a b)
  | repeated : plain c = true → marker cs = some (q,rest) →
      marker (lazyTail rest) = some (next,tail) → QuantifierError (c :: cs) .missingOperand

def violates : Limits → Bool
  | ⟨n,some m⟩ => decide (m < n)
  | _ => false

def quantifyError (xs : Chars) : Option Claim :=
  match marker xs with
  | some _ => some .missingOperand
  | none => do
    let c :: cs := xs | none
    if plain c then
      let (q,rest) ← marker cs
      if violates q then some (.bounds q.lo (q.hi.getD 0))
      else if (marker (lazyTail rest)).isSome then some .missingOperand else none
    else none

theorem quantifier_error (ok : quantifyError xs = some claim) : QuantifierError xs claim := by
  unfold quantifyError at ok
  split at ok
  next q hit =>
    obtain ⟨a,r⟩ := q
    cases ok
    exact .missing hit
  next =>
    cases xs with
    | nil => cases ok
    | cons c cs =>
      dsimp only at ok
      split at ok
      next atom =>
        obtain ⟨⟨q,t⟩,first,rest⟩ := Assign.bind_some_iff.mp ok
        dsimp only at rest
        split at rest
        next invalid =>
          cases rest
          obtain ⟨lo,hi⟩ := q
          cases hi with
          | none => cases invalid
          | some n => exact .reversed atom first (of_decide_eq_true invalid)
        next =>
          split at rest
          next again =>
            cases rest
            cases hit : marker (lazyTail t) with
            | none => rw [hit] at again;cases again
            | some more => exact .repeated atom first hit
          next => cases rest
      next => cases ok

theorem QuantifierError.impossible (bad : QuantifierError xs claim) (strict : Bool) :
    ¬ Permitted strict claim := by
  intro admissible
  cases bad with
  | missing | repeated => cases admissible
  | reversed _ _ lt =>
    cases admissible with
    | bounds le => exact Nat.not_lt_of_le le lt

theorem lazy_optional : quantifyError ['q','?','?'] = none ∧
    quantifyError ['q','?','?','?'] = some .missingOperand := ⟨rfl,rfl⟩

end JsProof.Objects.RegExpFault
