import Test262RegexpTermScan
import Test262RegexpFlagInstance

/-! A nonempty disjunction of single atoms or input-boundary assertions.
No groups, classes or matcher calls enter this flag-only fragment. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.RegexpTerm
open Values (Text)
open TypedArrayBrands (Reader)

def simple (n : Nat) : Bool := StringFlags.permits n || n == 94 || n == 36
def escape (n : Nat) : Bool := [102,110,114,116,118].contains n

def valid : Text → Bool
  | [x] => simple x
  | [92,x] => escape x
  | 92 :: x :: 124 :: tail => escape x && valid tail
  | x :: 124 :: tail => simple x && valid tail
  | _ => false

inductive Disjunction : Text → Prop
  | basic : simple x = true → Disjunction [x]
  | escaped : escape x = true → Disjunction [92,x]
  | left : simple x = true → Disjunction tail → Disjunction (x :: 124 :: tail)
  | escapedLeft : escape x = true → Disjunction tail → Disjunction (92 :: x :: 124 :: tail)

theorem disjunction (ok : valid pattern = true) : Disjunction pattern := by
  suffices ∀ n, ∀ xs : Text, xs.length < n → valid xs = true → Disjunction xs from
    this _ pattern (Nat.lt_succ_self _) ok
  intro n
  induction n with
  | zero => intro xs lt _; exact False.elim (Nat.not_lt_zero _ lt)
  | succ _ ih =>
    intro xs lt hit
    rw [valid.eq_def] at hit
    split at hit
    · exact .basic hit
    · exact .escaped hit
    · rw [Bool.and_eq_true] at hit
      have less := Nat.lt_of_succ_lt_succ lt
      exact .escapedLeft hit.1 (ih _ (Nat.lt_of_succ_lt (Nat.lt_of_succ_lt less)) hit.2)
    · rw [Bool.and_eq_true] at hit
      exact .left hit.1 (ih _ (Nat.lt_of_succ_lt (Nat.lt_of_succ_lt_succ lt)) hit.2)
    · cases hit

structure Pattern where
  body : Text
  flags : Text
  deriving Repr, Lean.ToExpr

def Pattern.valid (rx : Pattern) :=
  RegexpTerm.valid rx.body && StringFlags.legal rx.flags &&
    !(rx.flags.contains 117 && rx.flags.contains 118)

theorem sound {rx : Pattern} (ok : rx.valid = true) :
    Disjunction rx.body ∧ RegexpFlagAccess.Admissible rx.flags := by
  rw [Pattern.valid,Bool.and_eq_true,Bool.and_eq_true,Bool.not_eq_true',
      RegexpFlagAccess.unique_iff] at ok
  exact ⟨disjunction ok.1.1,ok.1.2,ok.2⟩

def token : Reader Pattern
  | .word text :: rest => do
    let '/' :: tail := bytes text | none
    let body := tail.takeWhile (· != '/')
    let '/' :: codes := tail.dropWhile (· != '/') | none
    let rx := Pattern.mk (body.map Char.toNat) (codes.map Char.toNat)
    guard rx.valid
    return (rx,rest)
  | _ => none

end JsProof.Test262.RegexpTerm
