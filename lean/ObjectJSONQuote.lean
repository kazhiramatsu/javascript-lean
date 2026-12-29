import ObjectStringIterator

/-! QuoteJSONString and UnicodeEscape in ECMA-262 (2026) §§25.5.4.3–4.
Reuse the UTF-16 iteration relation. A surrogate in a pair passes through
as part of that pair. Only unpaired surrogate code units need escaping. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.JSONWrite
open Values (Text)
open Strings.Iteration (Drains drains)

def digit (n : Nat) := if n < 10 then n + 48 else n + 87

def escape (u : Nat) : Text :=
  [92,117,digit (u / 4096 % 16),digit (u / 256 % 16),digit (u / 16 % 16),digit (u % 16)]

def single : Nat → Text
  | 8 => [92,98]
  | 9 => [92,116]
  | 10 => [92,110]
  | 12 => [92,102]
  | 13 => [92,114]
  | 34 => [92,34]
  | 92 => [92,92]
  | u => if u < 32 ∨ (0xd800 ≤ u ∧ u < 0xe000) then escape u else [u]

def encode : Text → Text
  | [u] => single u
  | cs => cs

def joinQuoted (chunks : List Text) : Text :=
  34 :: (chunks.flatMap encode ++ [34])

def quoted (units : Text) : Text := joinQuoted (Strings.Iteration.split units)

def Quoted (units output : Text) : Prop :=
  ∃ chunks, Drains (.ready units) chunks ∧ chunks.flatten = units ∧ output = joinQuoted chunks

theorem quoted_correct (xs : Text) : Quoted xs (quoted xs) :=
  ⟨_,drains xs,Strings.Iteration.roundtrip xs,rfl⟩

theorem surrogate_pair {u v : Nat} (pair : Values.Text.SurrogatePair u v) :
    quoted [u,v] = [34,u,v,34] := by
  unfold quoted
  rw [Strings.Iteration.split,ite_eq_left pair]
  rfl

theorem isolated_surrogate {u : Nat} (lo : 0xd800 ≤ u) (hi : u < 0xe000) :
    quoted [u] = 34 :: (escape u ++ [34]) := by
  change 34 :: ((single u ++ []) ++ [34]) = _
  have x : single u = escape u := by
    unfold single
    split <;> first | exact False.elim (Nat.not_lt_of_le lo (by decide)) |
      apply ite_eq_left; exact Or.inr ⟨lo,hi⟩
  rw [x,List.append_nil]

end JsProof.Objects.JSONWrite
