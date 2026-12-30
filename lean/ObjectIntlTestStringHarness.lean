import ObjectIntlTestStringSelection
import ObjectIntlOptionsProjectedReceiver

/-!
Expand the actual helper's value, rejection and fallback phases. noReturn
checks exclusion and suppresses the fallback call. Object conversion can
also happen outside the constructor, during extra lookup or String(value).
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.TestString
open Values (Text)
open Options (ascii Decision validate)
open Options.Choice (textValue)
open Digits.Access (peek)
open OptionsProjected (RangeFailure failure)

inductive Stage where
  | success (expected : Text)
  | failure
  deriving Repr, Lean.ToExpr, DecidableEq

structure Trial where
  input : Input
  stage : Stage
  deriving Repr, Lean.ToExpr, DecidableEq

def accepted (k : Site) : List Trial :=
  k.values.map (fun s => ⟨.text (ascii s),.success (ascii s)⟩) ++
    [⟨.method (ascii k.first),.success (ascii k.first)⟩]

def rejected (changed : Text) : List Trial :=
  [⟨.text (ascii "invalidValue"),.failure⟩,⟨.minusOne,.failure⟩,⟨.null,.failure⟩,
    ⟨.text changed,.failure⟩]

def fallback (k : Site) : List Trial :=
  if k.noReturn then [] else [⟨.missing,.success (ascii k.fallback)⟩]

def tasks (k : Site) (changed : Text) := accepted k ++ rejected changed ++ fallback k

/-- The constructor decides what to expose, independently of the
helper's property expectation. -/
def expose (k : Site) (x : Input) (t : Text) : Option Value :=
  match k with
  | .locale _ | .formatMatcher => none
  | .currencyDisplay _ =>
    if peek (bag k x) "style" = textValue (ascii "currency") then some (textValue t)
    else none
  | _ => some (textValue t)

def expected (k : Site) (t : Text) : Option Value :=
  if k.noReturn then none else some (textValue t)

def priority (s : Text) := Digits.Access.priority (textValue s)

def appropriate (k : Site) (t : Text) : Bool :=
  match k with
  | .priority => match priority t with
    | none => false
    | some p => decide (ascii p.label = t)
  | _ => true

theorem priority_ok {k t} (ok : appropriate k t = true) (target : k = Site.priority) :
    ∃ a : Digits.Input, ∃ p, Digits.Evaluated a .decimal (.ok p) ∧ ascii p.priority.label = t := by
  subst k
  rw [appropriate] at ok
  cases chosen : priority t with
  | none => rw [chosen] at ok;cases ok
  | some p =>
    rw [chosen] at ok
    have eq : ascii p.label = t := of_decide_eq_true ok
    let a : Digits.Input := {priority:=p}
    refine ⟨a,a.parts .decimal,Digits.evaluated ?_,eq⟩
    cases p <;> rfl

def matchesStage (k : Site) (x : Input) : Decision → Stage → Bool
  | .accepted t,.success desired => specific k x t && appropriate k t &&
      decide (expose k x t = expected k desired)
  | .rangeError,.failure => true
  | _,_ => false

def checks (k : Site) (r : Trial) :=
  usable r.input && matchesStage k r.input (decideOption k r.input) r.stage

inductive Completed (k : Site) (x : Input) : Decision → Stage → Prop where
  | accepted : specific k x t = true →
      (k = .priority → ∃ a : Digits.Input, ∃ p, Digits.Evaluated a .decimal (.ok p) ∧
        ascii p.priority.label = t) → expose k x t = expected k desired →
      ResultField.Fresh k.key (expected k desired) →
      Completed k x (.accepted t) (.success desired)
  | denied : RangeFailure → Completed k x .rangeError .failure

structure Finished (k : Site) (r : Trial) : Prop where
  selected : Selected k r.input (decideOption k r.input)
  assertion : Completed k r.input (decideOption k r.input) r.stage

theorem finished {k r} (ok : checks k r = true) : Finished k r := by
  rw [checks,Bool.and_eq_true] at ok
  refine ⟨selected _ ok.1,?_⟩
  have result := ok.2
  generalize decideOption k r.input = d at result ⊢
  generalize r.stage = a at result ⊢
  cases d with
  | rangeError =>
    cases a with
    | failure => exact .denied failure
    | success => cases result
  | accepted t =>
    cases a with
    | failure => cases result
    | success v =>
      rw [matchesStage,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at result
      exact .accepted result.1.1 (priority_ok result.1.2) result.2 (ResultField.fresh ..)

inductive Series (k : Site) : List Trial → Prop where
  | done : Series k []
  | step : Finished k r → Series k rest → Series k (r::rest)

theorem series {k : Site} {tests : List Trial} (ok : tests.all (checks k) = true) : Series k tests := by
  induction tests with
  | nil => exact .done
  | cons r rs ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    exact .step (finished ok.1) (ih ok.2)

/-- The first extra lookup on the method object misses its key. The
visible case does the final String conversion. Primitive strings are
unchanged by these extra conversions. -/
inductive Phase where
  | extraKey | construction | comparison
  deriving Repr, Lean.ToExpr, DecidableEq

def phases (k : Site) : List Phase :=
  (if k.extra then [Phase.extraKey] else []) ++ [.construction] ++
    (if k.noReturn then [] else [.comparison])

def Calls (k : Site) := ∀ p ∈ phases k, Converted k (.method (ascii k.first)) (ascii k.first)

theorem calls (k : Site) : Calls k := by
  intro _ _
  apply converted
  · cases k <;> rfl
  · rfl

end JsProof.Objects.Intl.TestString
