import Test262UriOctetsLoop

/-!
The only loop-dependent branch is the prefix skip. Each accepted prefix contributes exactly the rectangular suffix size. Helper calls happen once per lead and once per retained byte at every remaining level.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.UriOctets
open JsProof.Values JsProof.Objects
open JsProof.Test262.Compound.ArithmeticNumber (run)
open JsProof.Objects.Compound (Binary)
open UriBits (extract mask Extract)
open UriCodec (Mode escape Decodes)
open UriSurrogates (Make make_one make_two decoder)
open UriLiteral (Call)
open NumericSpaces (Steps)

def accumulate (value : Nat → Nat) (i : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => value i + accumulate value (i+1) n

def kept (k : Width) (a : Nat) :=
  accumulate (fun b => if skip k a b then 0 else 1) 128 64

def Width.pairs (k : Width) := accumulate (kept k) k.first k.size
def Width.calls (k : Width) := k.pairs*k.suffix
def Width.helpers (k : Width) :=
  k.size + k.pairs * match k with
    | .two => 1
    | .three => 1+64
    | .four => 1+64+64*64

def Width.expected : Width → Nat | .two => 1920 | .three => 61440 | .four => 983040
def Width.formats : Width → Nat | .two => 1950 | .three => 62416 | .four => 998645

theorem counted (k : Width) : k.calls = k.expected ∧ k.helpers = k.formats := by
  cases k <;> constructor <;> kernel_rfl

def Bump (i : Nat) := Exact (op .add (num i) (num 1)) (i+1)
def Counted (n : Nat) := Steps Bump n 0

theorem increments (fits : n ≤ 2^53) : Counted n := by
  refine UriUnits.steps fits (fun i lt => ?_)
  exact (Exact.literal (Nat.le_trans (Nat.le_of_lt lt) fits)).add
    (.literal (by decide)) (Nat.le_trans lt fits)

/-- Source loop comparisons use <= last. The stop bound is last+1. -/
theorem condition (bound : limit+1 ≤ 2^53) (within : i ≤ limit+1) :
    (Number.ofNat i).le (.ofNat limit) = decide (i < limit+1) := by
  rw [Number.natural_le (Nat.le_trans within bound) (Nat.le_trans (Nat.le_succ _) bound)]
  exact decide_eq_decide.mpr Nat.lt_succ_iff.symm

structure Runs (p : Program) : Prop where
  steps : Steps (First p) p.width.stop p.width.first
  totals : p.width.calls = p.width.expected ∧ p.width.helpers = p.width.formats
  count : Counted p.width.calls

theorem Runs.rows (r : Runs p) (live : Live p.width a b) : Visit p a b :=
  (((r.steps.bounds.2 _ live.lo live.hi).2.bounds.2 _ live.next.1 live.next.2)).live live.used

theorem runs (p : Program) : Runs p := by
  have totals := counted p.width
  refine ⟨every p,totals,increments ?_⟩
  rw [totals.1]
  cases p.width <;> decide

def approved (p : Program) :=
  decide (p.width.calls = p.width.expected ∧ p.width.helpers = p.width.formats)

theorem approved_iff : approved p = true ↔ Runs p :=
  ⟨fun _ => runs p,fun r => decide_eq_true r.totals⟩

end JsProof.Test262.UriOctets
