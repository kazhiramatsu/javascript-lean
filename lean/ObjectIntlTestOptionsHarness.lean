import ObjectIntlTestOptionsProjection

/-!
Expansion of the optional and implementation-dependent string phases
of testOption. Require a separate successful missing-value trial and a
nonempty validation list before quantifying over possible matcher data.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.TestOptions
open Values (Text)
open Options (ascii Decision)
open OptionsProjected (RangeFailure failure)
open TestString (Input Trial Stage usable)

def accepted (k : TextKey) : List Trial :=
  k.tests.map (fun s => ⟨.text (ascii s),.success (ascii s)⟩) ++
    [⟨.method (ascii k.first),.success (ascii k.first)⟩]

def trials (k : TextKey) (upper : Text) := accepted k ++ TestString.rejected upper

def comparison (k : TextKey) : Bool := k = .caseFirst

def matchesStage : Option Decision → Stage → Bool
  | some (.accepted t),.success expected => decide (t = expected)
  | some .rangeError,.failure => true
  | _,_ => false

def checks (k : TextKey) (r : Trial) :=
  usable r.input && matchesStage (selectedValue k r.input) r.stage

inductive Completed (k : TextKey) : Option Decision → Stage → Prop where
  | accepted : Consistent k (some t) → Completed k (some (.accepted t)) (.success t)
  | denied : RangeFailure → Completed k (some .rangeError) .failure

structure Finished (k : TextKey) (r : Trial) : Prop where
  selected : Selected k r.input (selectedValue k r.input)
  assertion : Completed k (selectedValue k r.input) r.stage

theorem finished {k r} (ok : checks k r = true) : Finished k r := by
  rw [checks,Bool.and_eq_true] at ok
  refine ⟨selected _ ok.1,?_⟩
  have result := ok.2
  generalize selectedValue k r.input = v at result ⊢
  generalize r.stage = a at result ⊢
  cases v with
  | none => cases result
  | some d =>
    cases d with
    | rangeError =>
      cases a with
      | failure => exact .denied failure
      | success => cases result
    | accepted t =>
      cases a with
      | failure => cases result
      | success expected =>
        have same : t = expected := of_decide_eq_true result
        subst expected
        exact .accepted (consistent k _)

inductive Series (k : TextKey) : List Trial → Prop where
  | done : Series k []
  | step : Finished k r → Series k rest → Series k (r::rest)

theorem series {k : TextKey} {tests : List Trial} (ok : tests.all (checks k) = true) : Series k tests := by
  induction tests with
  | nil => exact .done
  | cons r rs ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    exact .step (finished ok.1) (ih ok.2)

/-- The closure performs String(value) again only on the non-ILD path,
even if the optional property is missing in the result. -/
def phases (k : TextKey) : List TestString.Phase :=
  [.construction] ++ if comparison k then [.comparison] else []

def Calls (k : TextKey) := ∀ p ∈ phases k, Converted k (.method (ascii k.first)) (ascii k.first)

theorem calls (k : TextKey) : Calls k := by
  intro _ _
  apply converted
  · cases k with
    | caseFirst => rfl
    | field c => cases c <;> rfl
  · rfl

structure Whole (k : TextKey) (upper : Text) : Prop where
  visible : Series k (trials k upper)
  calls : Calls k
  fallback : Selected k .missing none ∧ Consistent k none
  total : (trials k upper).length + 1 = k.tests.length + 6

theorem whole {k upper} (y : (trials k upper).all (checks k) = true) : Whole k upper := by
  refine ⟨series y,calls _,⟨selected k (x:=.missing) rfl,consistent k _⟩,?_⟩
  cases k with
  | caseFirst => rfl
  | field c => cases c <;> rfl

end JsProof.Objects.Intl.TestOptions
