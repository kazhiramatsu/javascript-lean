import Test262FunctionNamePropertyCheck

/-! All sample rows are checked against an explicit rendering premise. Equal input slots give equal property keys for both creation and readback. -/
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

open RegExpReplacementRendering (compact)

def checkWith (r : Render) (p : Program) := FunctionNameFor.checkAll (acceptsRow r p) p.samples
def check (p : Program) := checkWith compact p

theorem agreed {r} (ok : Spells r) (qs : List Observation) (x : Sample) (f : Form) :
    qs.all (aligned r x f) = qs.all (aligned compact x f) := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    rw [List.all_cons,List.all_cons,ih]
    unfold aligned
    rw [display_eq ok]

theorem same_row {r} (ok : Spells r) (p : Program) (x : Sample) :
    acceptsRow r p x = acceptsRow compact p x := by
  unfold acceptsRow
  split
  · rfl
  · rw [agreed ok]

def Verified (p : Program) :=
  RegExpReplacementRendering.Pair original literal ∧
  ∀ r, Spells r → Checked (Observed r p) p.samples

theorem verified {p} (ok : check p = true) : Verified p := by
  refine ⟨choices,fun r sp => ?_⟩
  refine checked (test:=acceptsRow compact p) (fun {x} seen => ?_) ok
  exact observed ((same_row sp p x).trans seen)

open RegExpReplacementRendering (grouped)

def differs (x : Sample) (f : Form) (q : Observation) :=
  aligned compact x f q && !(aligned grouped x f q)

def signal (p : Program) :=
  match p.samples with
  | [] => false
  | x::_ =>
    match FunctionNameFor.compile x.code with
    | none => false
    | some f => p.queries.any (differs x f)

def Contrast (p : Program) :=
  ∃ x f q, x ∈ p.samples ∧ q ∈ p.queries ∧ FunctionNameFor.compile x.code = some f ∧
    Matching compact x f q ∧ Post grouped f q.property ∧ ¬ Matching grouped x f q

theorem changed {x f qs} (ok : List.any qs (differs x f) = true) :
    ∃ q, q ∈ qs ∧ Matching compact x f q ∧ Post grouped f q.property ∧
      ¬ Matching grouped x f q := by
  induction qs with
  | nil => cases ok
  | cons q qs ih =>
    cases result : differs x f q with
    | false =>
      rw [List.any_cons,result] at ok
      obtain ⟨q,found,diff⟩ := ih ok
      exact ⟨_,List.Mem.tail _ found,diff⟩
    | true =>
      obtain ⟨yes,no⟩ := Bool.and_eq_true_iff.mp result
      refine ⟨_,List.Mem.head _,⟨post ..,of_decide_eq_true yes⟩,post ..,?_⟩
      intro bad
      have good : aligned grouped x f q = true := decide_eq_true bad.2
      rw [good] at no
      cases no

theorem contrasted {p} (ok : signal p = true) : Contrast p := by
  unfold signal at ok
  split at ok
  · cases ok
  next x rest rows =>
    split at ok
    · cases ok
    next f parsed =>
      obtain ⟨q,found,a,b,c⟩ := changed ok
      refine ⟨_,_,_,?_,found,parsed,a,b,c⟩
      rw [rows]
      exact .head _

end JsProof.Test262.FunctionNameProperty
