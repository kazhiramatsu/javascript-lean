import Test262NumericTextRules

/-!
A numeric separator can occur in a source numeral but never in a
StringNumericLiteral. Prove that prohibited units survive trimming,
sign processing and all decimal, radix and exponent digit scans.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.NumericText
open Values

theorem Scans.retains (h : Scans b v k s d) (bad : digit b u = none)
    (inside : u ∈ s) : u ∈ d.rest := by
  induction h with
  | nil => cases inside
  | stop => exact inside
  | next yes _ ih =>
    cases inside with
    | head => rw [bad] at yes;cases yes
    | tail _ more => exact ih more

namespace Invalid
variable {s : Text}
def infinity : Text := [73,110,102,105,110,105,116,121]

structure Excluded (u : Nat) : Prop where
  nonspace : space u = false
  digit2 : digit 2 u = none
  digit8 : digit 8 u = none
  digit10 : digit 10 u = none
  digit16 : digit 16 u = none
  signPlus : u ≠ 43
  signMinus : u ≠ 45
  dot : u ≠ 46
  upper : u ≠ 69
  lower : u ≠ 101
  word : u ∉ infinity
  zero : u ≠ 48
  prefixes : u ∉ ([88,120,66,98,79,111] : Text)

theorem underscore : Excluded 95 := by
  constructor <;> first
    | rfl
    | (simp only [infinity,List.mem_cons,List.not_mem_nil]; decide)
    | decide
theorem mongolian : Excluded 0x180e := by
  constructor <;> first
    | rfl
    | (simp only [infinity,List.mem_cons,List.not_mem_nil]; decide)
    | decide

theorem tail (different : u ≠ c) (mem : u ∈ (c :: s : Text)) : u ∈ s := by
  cases mem with
  | head => exact (different rfl).elim
  | tail _ rest => exact rest

theorem drop (bad : space u = false) (hit : u ∈ s) : u ∈ s.dropWhile space := by
  induction s with
  | nil => cases hit
  | cons c cs ih =>
    rw [List.dropWhile_cons]
    split
    next yes =>
      refine ih (tail ?_ hit)
      intro eq
      rw [← eq,bad] at yes
      cases yes
    next => exact hit

theorem trimmed (bad : Excluded u) (hit : u ∈ s) : u ∈ trim s :=
  List.mem_reverse.mpr (drop bad.nonspace (List.mem_reverse.mpr (drop bad.nonspace hit)))

theorem unsigned (bad : Excluded u) (hit : u ∈ s) : u ∈ (sign s).2 := by
  cases s with
  | nil => cases hit
  | cons c cs =>
    by_cases plus : c = 43
    · subst c; exact tail bad.signPlus hit
    by_cases minus : c = 45
    · subst c; exact tail bad.signMinus hit
    rw [sign.eq_3 _ (fun _ eq => plus (List.cons.inj eq).1)
      (fun _ eq => minus (List.cons.inj eq).1)]
    exact hit

theorem unfinished (bad : digit b u = none) (hit : u ∈ s) (v k : Nat) :
    (scan b v k s).rest.isEmpty = false := by
  have remains := (scan_complete b v k s).retains bad hit
  cases rest : (scan b v k s).rest with
  | nil => rw [rest] at remains;cases remains
  | cons => rfl

theorem integer_none (bad : digit b u = none) (hit : u ∈ s) : integer b s = none := by
  rw [integer]
  dsimp only
  rw [unfinished bad hit,Bool.and_false]
  rfl

theorem numeric_beq {xs ys : Text} (h : (xs == ys) = true) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> first | rfl | cases h
  | cons x xs ih =>
    cases ys with
    | nil => cases h
    | cons y ys =>
      change (x == y && (xs == ys)) = true at h
      rw [Bool.and_eq_true] at h
      obtain ⟨a,b⟩ := h
      rw [Nat.eq_of_beq_eq_true a,ih b]

theorem not_infinity (bad : Excluded u) (hit : u ∈ s) : (s == infinity) = false := by
  refine Bool.eq_false_iff.mpr (fun eq => bad.word ?_)
  rw [← numeric_beq eq]
  exact hit

end Invalid
end JsProof.Test262.NumericText
