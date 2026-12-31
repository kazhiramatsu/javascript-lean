import Test262FunctionNameAssignmentEffect

/-! The Boolean from the source table is used only for the expected
argument to assert.sameValue. Every actual title follows from the
actual function expression and the surrounding syntax. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionNameAssignment
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V)
open FunctionHeritage (take tight)
open JsProof.Test262.Runtime (Tokens Lexeme Input)
open FunctionAnonymousBinding (scanBody)
open FunctionNameFor (Sample Form Checked checked title Created created)

structure Query where
  site : Site
  named : Text
  other : Text
  deriving Repr, Lean.ToExpr

abbrev Script := List Query

def Query.expected (q : Query) (x : Sample) := if x.named then q.named else q.other
def Query.aligned (q : Query) (x : Sample) (f : Form) :=
  decide (q.site.result f = q.expected x)

def Observed (x : Sample) (f : Form) (q : Query) :=
  Created (q.site.input f) q.site.hint ∧
  Action q.site (.object 1) ∧ q.site.result f = q.expected x

theorem observed {x f q} (ok : Query.aligned q x f = true) : Observed x f q :=
  ⟨created ..,acted ..,of_decide_eq_true ok⟩

inductive Ran (x : Sample) (f : Form) : Script → Prop where
  | done : Ran x f []
  | more : Observed x f q → Ran x f qs → Ran x f (q::qs)

def evaluate (x : Sample) (f : Form) (qs : Script) := qs.all fun q => q.aligned x f

theorem ran {x f qs} (ok : evaluate x f qs = true) : Ran x f qs := by
  induction qs with
  | nil => exact .done
  | cons q qs ih =>
    obtain ⟨h,t⟩ := Bool.and_eq_true_iff.mp ok
    exact .more (observed h) (ih t)

end JsProof.Test262.FunctionNameAssignment
