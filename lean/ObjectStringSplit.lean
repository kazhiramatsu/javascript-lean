import ObjectStringReplace

/-! ECMA-262 (2025) §22.1.3.23 after the protocol gate and primitive
conversions. Limits apply to the fields, including empty ones. Splitting
at the empty string operates on UTF-16 units rather than code points. -/
set_option backward.match.sparseCases false

namespace JsProof.Objects.Strings.Splitting
open Values (Text Number)
open Replacement (positions gap Matches First)

def limit : Option Nat → Nat
  | none => 4294967295
  | some n => n % 4294967296

theorem small_limit (ok : n < 4294967296) :
    ArraySearch.truncate (Number.ofNat n) = .natural n ∧ limit (some n) = n :=
  ⟨ArraySearch.trunc_nat (Nat.le_trans (Nat.le_of_lt ok) (by decide)),Nat.mod_eq_of_lt ok⟩

def fields (s q : Text) (i : Nat) : List Nat → List Text
  | [] => [s.drop i]
  | j :: rest => gap s i j :: fields s q (j + q.length) rest

def split (s : Text) (separator : Option Text) (n : Nat) : List Text :=
  match separator with
  | none => [s].take n
  | some [] => (s.take n).map fun u => [u]
  | some q => (fields s q 0 (positions .all s q)).take n

inductive Cuts (s q : Text) : Nat → Nat → List Text → Prop where
  | full : Cuts s q i 0 []
  | done : (∀ j, i ≤ j → ¬Occurrence.At s q j) → Cuts s q i (n+1) [s.drop i]
  | step : First s q i j → Cuts s q (j + q.length) n rest →
      Cuts s q i (n+1) (gap s i j :: rest)

inductive Split (s : Text) : Option Text → Nat → List Text → Prop where
  | absent : Split s none n ([s].take n)
  | units : Split s (some []) n ((s.take n).map fun u => [u])
  | fields : q ≠ [] → Cuts s q 0 n out → Split s (some q) n out

variable {s q : Text} {i n : Nat} {is : List Nat} {out : List Text}

theorem advance (ok : q ≠ []) (i : Nat) : Replacement.next q i = i + q.length := by
  cases q with
  | nil => exact False.elim (ok rfl)
  | cons hd tl =>
    exact congrArg (i + ·) (Nat.max_eq_right (show 1 ≤ (hd :: tl).length from Nat.zero_lt_succ _))

theorem cuts (known : Matches s q .all i is) (ok : q ≠ []) (n : Nat) :
    Cuts s q i n ((fields s q i is).take n) := by
  induction is generalizing i n with
  | nil =>
    cases known with
    | done no =>
      cases n with
      | zero => exact .full
      | succ k => cases k <;> exact .done no
  | cons j rest ih =>
    cases known with
    | more hit tail =>
      cases n with
      | zero => exact .full
      | succ k =>
        rw [advance ok] at tail
        exact .step hit (ih tail k)

theorem selected (s : Text) (sep : Option Text) (n : Nat) : Split s sep n (split s sep n) := by
  cases sep with
  | none => exact .absent
  | some q =>
    cases q with
    | nil => exact .units
    | cons c cs =>
      have yes : c :: cs ≠ [] := fun eq => by cases eq
      exact .fields yes (cuts (Replacement.correct .all _ _) yes _)

theorem Cuts.unique (a : Cuts s q i n out) (b : Cuts s q i n other) : out = other := by
  induction a generalizing other with
  | full => cases b;rfl
  | done no =>
    cases b with
    | done => rfl
    | step hit _ => exact False.elim (no _ hit.1 hit.2.1)
  | step hit _ ih =>
    cases b with
    | done no => exact False.elim (no _ hit.1 hit.2.1)
    | step other rest =>
      cases hit.unique other
      rw [ih rest]

theorem split_iff : split s sep n = out ↔ Split s sep n out := by
  constructor
  · intro eq;cases eq;exact selected ..
  · intro ok
    cases ok with
    | units | absent => rfl
    | @fields q _ _ yes proof =>
      cases q with
      | nil => exact False.elim (yes rfl)
      | cons => exact (cuts (Replacement.correct .all _ _) yes _).unique proof

end JsProof.Objects.Strings.Splitting
