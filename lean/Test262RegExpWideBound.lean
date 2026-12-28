import ObjectRegExpWideExec
import Test262NumberText

/-! Compile decimal minima and maxima as mathematical integers.
For Number.MAX_SAFE_INTEGER, check the common binary64 spelling
once. The parser and executor do not convert quantifiers via Float. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.RegExpWide
open Objects
open Values (Text Number)

def decimal (c : Nat) := decide (48 ≤ c ∧ c ≤ 57)

def digits : Text → Text × Text
  | [] => ([],[])
  | c :: cs => if decimal c then (c :: (digits cs).1,(digits cs).2)
    else ([],c :: cs)

theorem head_digit (yes : decimal c = true) (t : Text) :
    digits (c :: t) = (c :: (digits t).1,(digits t).2) := by
  rw [digits,ite_eq_left yes]

theorem head_other (no : decimal c = false) (t : Text) :
    digits (c :: t) = ([],c :: t) := by
  rw [digits,no];rfl

theorem split_digits (s : Text) :
    (digits s).1 ++ (digits s).2 = s ∧ ((digits s).1.all decimal) = true ∧
      (∀ c t, (digits s).2 = c :: t → decimal c = false) := by
  induction s with
  | nil => exact ⟨rfl,rfl,by intro _ _ h;cases h⟩
  | cons c t ih =>
    cases h : decimal c with
    | true =>
      rw [head_digit h]
      exact ⟨congrArg (List.cons _) ih.1,by rw [List.all_cons,h,ih.2.1];rfl,ih.2.2⟩
    | false =>
      rw [head_other h]
      exact ⟨rfl,rfl,by intro _ _ eq;cases eq;exact h⟩

def value (ds : Text) := ds.foldl (fun n d => n*10+(d-48)) 0

def number (s : Text) : Option (Nat × Text) := do
  let (ds,t) := digits s
  let n := value ds
  if ds ≠ [] ∧ n ≤ ArraySearch.limit then return (n,t) else none

theorem number_exact (ok : number s = some (n,t)) :
    ∃ ds, s = ds ++ t ∧ ds ≠ [] ∧ ds.all decimal = true ∧
      value ds = n ∧ n ≤ ArraySearch.limit ∧ (∀ c rest, t = c :: rest → decimal c = false) := by
  have facts := split_digits s
  unfold number at ok
  dsimp only at ok
  split at ok
  next bound =>
    cases ok
    exact ⟨_,facts.1.symm,bound.1,facts.2.1,rfl,bound.2,facts.2.2⟩
  next => cases ok

def maximum := Number.ofNat ArraySearch.limit
def spelling := NumberText.digits ArraySearch.limit

theorem safe : ArraySearch.limit = 9007199254740991 ∧ ArraySearch.limit = 2^53-1 := ⟨rfl,rfl⟩
theorem bound_spelling : NumberText.render maximum = some spelling := by decide +kernel
theorem bound_value : number spelling = some (ArraySearch.limit,[]) := rfl

end JsProof.Test262.RegExpWide
