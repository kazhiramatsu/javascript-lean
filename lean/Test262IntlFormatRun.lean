import Test262IntlFormatValue
import Test262IntlFormatLoops
import Test262IntlFormatDiagnostic
import ObjectIntlFormatMap

/-!
Execute all nested loops in order. The same checked literals
drive all three cases. A compareArray assertion accounts for one
assertion per settings pair and one comparison per element.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlFormat
open Values Objects


open Objects.Intl.Format (Input Money Locale Request Choice Data Matched matched Copied copied values)
open ArrayCallback.Dense (buffer)

def Program.inputs (p : Program) := p.literals.map Literal.input
def Program.count (p : Program) := p.locales.length*p.choices.length
def Program.comparisons (p : Program) := p.count*p.literals.length
def Program.assertions (p : Program) := if p.mode = .map then p.count else p.comparisons

def source (xs : List Input) : Heap Unit :=
  ⟨[buffer none (values xs),{},{}],()⟩
def noCalls : Calls Unit := fun _ _ _ h => (.typeError,h)

structure Pair (d : Data) (m : Mode) (r : Request) (xs : List Input) : Prop where
  detail : (r.options = .omitted ∧ printed r.options = Intl.Options.ascii "undefined") ∨
    JSON r.options
  equal : Matched d r xs
  arrays : m = .map → ∃ t u, Copied d r xs noCalls 0 1 2 (source xs) t u none

theorem pair (d : Data) (m : Mode) (r : Request) {xs : List Input} (small : xs.length ≤ 64) :
    Pair d m r xs :=
  ⟨message _,matched d r xs,
    fun _ => copied d r xs noCalls 0 1 2 (source xs) none rfl (Nat.le_trans small (by decide))⟩

inductive Inner (d : Data) (m : Mode) (l : Locale) (xs : List Input) :
    List Choice → Nat → Prop where
  | done : Inner d m l xs [] 0
  | step : Pair d m ⟨l,q⟩ xs → Inner d m l xs qs n →
      Inner d m l xs (q::qs) (xs.length+n)

inductive Outer (d : Data) (m : Mode) (qs : List Choice) (xs : List Input) :
    List Locale → Nat → Prop where
  | done : Outer d m qs xs [] 0
  | step : Inner d m l xs qs n → Outer d m qs xs ls k → Outer d m qs xs (l::ls) (n+k)

theorem inside (d : Data) (m : Mode) (l : Locale) {xs : List Input} (small : xs.length ≤ 64)
    (qs : List Choice) : Inner d m l xs qs (qs.length*xs.length) := by
  induction qs with
  | nil => rw [List.length_nil,Nat.zero_mul];exact .done
  | cons q qs ih =>
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact .step (pair d m _ small) ih

theorem outside (d : Data) (m : Mode) {xs : List Input} (small : xs.length ≤ 64)
    (qs : List Choice) (ls : List Locale) :
    Outer d m qs xs ls (ls.length*qs.length*xs.length) := by
  induction ls with
  | nil => rw [List.length_nil,Nat.zero_mul,Nat.zero_mul];exact .done
  | cons l ls ih =>
    rw [List.length_cons,Nat.succ_mul,Nat.add_mul,Nat.add_comm]
    exact .step (inside _ _ _ small _) ih
end JsProof.Test262.IntlFormat
