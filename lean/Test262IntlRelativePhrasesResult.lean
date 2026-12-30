import Test262IntlRelativePhrasesParse
import ObjectIntlPhraseFormat

/-!
Use the source's actual unit labels, argument values, exception
lookup keys and formatting templates for its expected side. The
locale model computes every result without reading that table.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlRelativePhrases
open Values Objects


open Intl.Phrase
open Intl.Options (ascii)

inductive Answer where
  | text (t : Text)
  | parts (ps : List Intl.Relative.Part)
  deriving DecidableEq

def Assertion.expected (row : Row) : Assertion → Option Answer
  | .string x => do return .text (← x.eval row)
  | .parts k xs => do
    let items ← fields row xs
    match k.bind row.get with
    | some s => return .parts [⟨ascii "literal",s,none⟩]
    | none => return .parts items

def project (array : Bool) (ps : List Intl.Relative.Part) : Answer :=
  if array then .parts ps else .text (ps.flatMap Intl.Relative.Part.value)

def result (policy : Policy) (p : Program) (u : UnitId) (q : Sample) : Answer :=
  project p.array (parts policy p.layout u q)

def Holds (policy : Policy) (p : Program) (r : Row) (c : Check) :=
  c.expected.expected r = some (result policy p r.unit c.input)

def Complete (policy : Policy) (p : Program) :=
  ∀ r ∈ p.rows, ∀ c ∈ p.checks, Holds policy p r c

def samples (array : Bool) : List Sample :=
  [.thousand,.ten,.two,.one,.zero,.minusZero,.minusOne,.minusTwo,.minusTen,.minusThousand]
    ++ if array then [.fraction] else []

def agrees (p : Program) (row : Row) (c : Check) :=
  decide (c.expected.expected row = some (result .magnitude p row.unit c.input))

def verify (p : Program) :=
  decide (p.rows.map Row.unit = units) &&
  decide (p.checks.map Check.input = samples p.array) &&
  p.rows.all fun row => p.checks.all (agrees p row)

theorem complete {p : Program}
    (checked : (p.rows.all fun row => p.checks.all (agrees p row)) = true) :
    Complete .magnitude p := by
  intro r hr c hc
  unfold Holds
  exact of_decide_eq_true ((checked_all ..).mp ((checked_all ..).mp checked r hr) c hc)

def firstSix : List Sample := [.thousand,.ten,.two,.one,.zero,.minusZero]

theorem prefix_agreement (p : Program) (u : UnitId) {q : Sample} (small : q ∈ firstSix) :
    result .signed p u q = result .magnitude p u q := by
  have all : firstSix.all (fun v => decide (v.negative = false ∨ v.numerator = 0)) = true :=
    by kernel_rfl
  have z := of_decide_eq_true ((checked_all ..).mp all q small)
  exact congrArg (project p.array) (coincide p.layout u q z)

theorem distinct (l : Layout) (array : Bool) :
    project array (parts .signed l .second .minusOne) ≠
    project array (parts .magnitude l .second .minusOne) := by
  apply of_decide_eq_false
  cases l <;> cases array <;> kernel_rfl

end JsProof.Test262.IntlRelativePhrases
