import Test262HarnessFactsHex
import Test262HarnessFactsLocale
import Test262Number
import Test262KeyedValidNaN
import Test262HarnessRosterRead

/-!
Evaluate every assertion in order. The nine NaN inputs are the shared authenticated arithmetic expressions. The tcoHelper assertion compares the helper constant, not stack behavior.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.HarnessFacts
open Values (Number Text Datum)
open GeneratorMeta (ascii)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight textToken numberToken)

abbrev lex := HarnessRoster.lex

inductive Helper where
  | nans | hex | limit | locale
  deriving Repr, DecidableEq, Lean.ToExpr

structure Argument where
  percent : Bool
  input : Number
  expected : Text
  deriving Repr, Lean.ToExpr

def Argument.answer (a : Argument) :=
  if a.percent then Hex.percent a.input else Hex.full a.input

inductive Program where
  | nans (expected : Bool)
  | hex (examples : List Argument)
  | limit (value : Nat)
  | locale (examples : List (Text × Text))
  deriving Repr, Lean.ToExpr

def Program.helper : Program → Helper
  | .nans _ => .nans
  | .hex _ => .hex
  | .limit _ => .limit
  | .locale _ => .locale

inductive Tested (p : α → Prop) : List α → Prop where
  | last : p x → Tested p [x]
  | next : p x → Tested p (y::xs) → Tested p (x::y::xs)

def validate (p : α → Bool) : List α → Bool
  | [] => false
  | [x] => p x
  | x::y::xs => p x && validate p (y::xs)

theorem validate_iff {p : α → Bool} {q : α → Prop} (conv : ∀ x, p x = true ↔ q x) :
    validate p xs = true ↔ Tested q xs := by
  constructor
  · induction xs with
    | nil => intro bad;cases bad
    | cons x tail ih =>
      cases tail with
      | nil => exact fun ok => .last ((conv x).mp ok)
      | cons y rest =>
        rw [validate,Bool.and_eq_true,conv]
        exact fun ok => .next ok.1 (ih ok.2)
  · intro ok
    induction ok with
    | last first => exact (conv _).mpr first
    | next first _ rest => rw [validate,Bool.and_eq_true];exact ⟨(conv _).mpr first,rest⟩

inductive Loop (expected : Bool) : Nat → List Number → Nat → Prop where
  | done : Loop expected i [] i
  | next (observed : NumberOps.isNaN (.number n) = expected) (tail : Loop expected (i+1) ns stop) :
      Loop expected i (n::ns) stop

theorem checked (i k : Nat) : Loop true i (List.replicate k .nan) (i+k) := by
  induction k generalizing i with
  | zero => exact .done
  | succ k ih =>
    rw [List.replicate_succ,Nat.add_succ,← Nat.succ_add]
    exact .next ((NumberOps.isNaN_iff _).mpr rfl) (ih _)

def Passed : Program → Prop
  | .hex xs => Tested (fun a => a.answer = some a.expected) xs
  | .locale xs => Tested (fun pair => Locale.Returns pair.1 pair.2) xs
  | .nans b => ∃ ns, KeyedValid.NanInputs.inputs = some ns ∧ Loop b 0 ns 9
  | .limit n => Number.sameValue (.ofNat 100000) (.ofNat n) = true

def evaluate : Program → Bool
  | .hex xs => validate (fun a => decide (a.answer = some a.expected)) xs
  | .locale xs => validate (fun pair => decide (Locale.base pair.1 = pair.2)) xs
  | .nans b => b
  | .limit n => decide (Number.ofNat 100000 = Number.ofNat n)

theorem evaluate_iff : evaluate p = true ↔ Passed p := by
  cases p with
  | hex xs =>
    exact validate_iff (p := fun a : Argument => decide (a.answer = some a.expected))
      (fun _ => decide_eq_true_iff)
  | locale xs =>
    apply validate_iff
    intro pair
    rw [decide_eq_true_eq]
    exact Locale.base_iff
  | nans b =>
    rw [evaluate,Passed,KeyedValid.NanInputs.inputs_nan]
    constructor
    · intro eq;subst b;exact ⟨_,rfl,checked 0 9⟩
    · rintro ⟨_,eq,run⟩
      cases eq
      change Loop b 0 (.nan::List.replicate 8 .nan) 9 at run
      cases run with
      | next yes _ => exact yes.symm.trans ((NumberOps.isNaN_iff _).mpr rfl)
  | limit n => rw [evaluate,Passed,decide_eq_true_eq,Number.sameValue_iff]

def Runs (helper : Helper) (p : Program) := p.helper = helper ∧ Passed p
def approved (helper : Helper) (p : Program) := decide (p.helper = helper) && evaluate p

theorem approved_iff : approved helper p = true ↔ Runs helper p := by
  rw [approved,Bool.and_eq_true,decide_eq_true_eq,evaluate_iff,Runs]

end JsProof.Test262.HarnessFacts
