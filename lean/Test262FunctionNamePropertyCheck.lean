import Test262FunctionNamePropertyRead

/-! Separate the stored function identity from the expected name.
Only the source Boolean chooses which argument the assertion expects. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionNameProperty
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V)
open FunctionHeritage (take tight)
open JsProof.Test262.Runtime (Tokens Lexeme Input)
open FunctionAnonymousBinding (scanBody)
open FunctionNameFor (Sample Form Checked checked title Created created)
open FunctionMetadata (Role Label Resolved)
open Objects.RegExpDisplay (Original Render)

def Observation.expected (q : Observation) (x : Sample) := if x.named then q.yes else q.no

def aligned (r : Render) (x : Sample) (f : Form) (q : Observation) :=
  decide (title f (q.property.display r) = q.expected x)

def Matching (r : Render) (x : Sample) (f : Form) (q : Observation) :=
  Post r f q.property ∧ title f (q.property.display r) = q.expected x

inductive Matched (r : Render) (x : Sample) (f : Form) : List Observation → Prop where
  | done : Matched r x f []
  | step : Matching r x f q → Matched r x f qs → Matched r x f (q::qs)

def acceptsRow (r : Render) (p : Program) (x : Sample) :=
  match FunctionNameFor.compile x.code with
  | none => false
  | some f => p.queries.all (aligned r x f) && decide (p.legacyName = [])

def Observed (r : Render) (p : Program) (x : Sample) :=
  ∃ f, FunctionNameFor.compile x.code = some f ∧ Matched r x f p.queries ∧
    LegacyPost ∧ p.legacyName = []

theorem all_queries {r x f qs} (ok : List.all qs (aligned r x f) = true) :
    Matched r x f qs := by
  induction qs with
  | nil => exact .done
  | cons q qs ih =>
    obtain ⟨seen,rest⟩ := Bool.and_eq_true_iff.mp ok
    exact .step ⟨post ..,of_decide_eq_true seen⟩ (ih rest)

theorem observed {r p x} (ok : acceptsRow r p x = true) : Observed r p x := by
  unfold acceptsRow at ok
  split at ok
  · cases ok
  next f hit =>
    obtain ⟨seen,expected⟩ := Bool.and_eq_true_iff.mp ok
    exact ⟨_,hit,all_queries seen,legacy_post,of_decide_eq_true expected⟩

theorem display_eq {r} (ok : Spells r) (k : Name) :
    k.display r = k.display RegExpReplacementRendering.compact := by
  cases k <;> try rfl
  change rendered r = _
  unfold rendered
  rw [show r original = [97] from ok]
  rfl

end JsProof.Test262.FunctionNameProperty
