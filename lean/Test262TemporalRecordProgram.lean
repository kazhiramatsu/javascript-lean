import Test262TemporalRecordWrite

/-!
One literal binding or a for-of table can supply the calendar name.
The digests cover the helpers separately, so require the exact helper
mode. Compute all expected results independently of assertion text.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
namespace JsProof.Test262.TemporalRecord
open Objects Objects.Temporal
open TemporalInvalid (Site Realm Fixture Attempt Operand Shared Ready)
open TemporalTypes (Part Bag Global TypeErrorInfo Clean Stored)
open TemporalWrong (Printable)
open TemporalText (Bound Expect)
open GeneratorMeta (V key ascii)
open Values (Text Datum)

inductive Inputs where
  | once (x : Text)
  | loop (xs : List Text)
  deriving Lean.ToExpr

def Inputs.items : Inputs → List Text
  | .once x => [x]
  | .loop xs => xs

structure Program where
  site : Site
  binding : Option Fixture
  inputs : Inputs
  fields : Bag
  steps : List Step
  change : Option Change
  deriving Lean.ToExpr

def uses (steps : List Step) := steps.any fun step => step.tests.any fun a => a.target.usesHelper

def check (helpers : Bool) (p : Program) :=
  decide (uses p.steps = helpers) && p.site.target.admitted &&
    TemporalInvalid.prepared p.site p.binding && !p.inputs.items.isEmpty &&
    decide (p.inputs.items.length ≤ Arrays.maxLength) &&
    p.inputs.items.all CalendarId.extracted && !p.steps.isEmpty &&
    p.change.all (Change.check p.site p.binding) &&
    match decode p.site.family p.fields with
    | some v => p.steps.all (checkStep p.site v p.binding)
    | none => false

structure Checked (helpers : Bool) (p : Program) (v : ISO.Reading) : Prop where
  harness : uses p.steps = helpers
  listed : p.site.target.Listed
  setup : TemporalInvalid.prepared p.site p.binding = true
  examples : p.inputs.items.isEmpty = false
  small : p.inputs.items.length ≤ Arrays.maxLength
  calendar : ∀ x, x ∈ p.inputs.items → CalendarId.Recognized x
  tests : p.steps.isEmpty = false
  after : p.change.all (Change.check p.site p.binding) = true
  valid : Decoded p.site.family p.fields v
  passed : ∀ step, step ∈ p.steps → ∃ out, Passed p.site v p.binding step out

theorem checked {helpers p} (ok : check helpers p = true) : ∃ v, Checked helpers p v := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨mode,listed⟩,setup⟩,examples⟩,small⟩,ids⟩,tests⟩,after⟩,rest⟩ := ok
  cases found : decode p.site.family p.fields with
  | none => rw [found] at rest; cases rest
  | some v =>
    rw [found] at rest
    exact ⟨v,mode,TemporalBuiltin.listed listed,setup,examples,small,
      (fun x mem => CalendarId.recognized ((Values.checked_all _ _).mp ids x mem)),
      tests,after,decoded found,(fun step mem => passed ((Values.checked_all _ _).mp rest step mem))⟩

theorem Checked.unique {helpers p v h v'} (ok : Checked helpers p v) (other : Checked h p v') :
    helpers = h ∧ v = v' :=
  ⟨ok.harness.symm.trans other.harness,ok.valid.unique other.valid⟩

end JsProof.Test262.TemporalRecord
