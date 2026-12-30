import Test262IntlDurationOptsInput
import Test262IntlDurationStylesQueries

/-!
Use the resolvedOptions result proof for successes and distinguish an invalid GetOption value from a style conflict or a later constructor failure. Earlier and later names are selected by the resolved trace.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDurationOpts
open Values Objects


open Intl.Duration (Axis)
open Intl.Duration.Styles
open Intl.Options (ascii)
open Intl.Options.Choice (textValue)
open Intl.TestString (Input Stage Trial usable)
open Intl.OptionsProjected (RangeFailure failure)

def prefixTo (k : Axis) :=
  prelude ++ (ordered.takeWhile (fun u => u != k)).flatMap (fun u => [u.name,displayName u]) ++
  [k.name]

def invocation (k : Axis) (x : Input) (t : Text) : IntlDurationStyles.Trial :=
  ⟨.omitted,some (image k x),.fields [(k.name,some (textValue t))]⟩

def range (k : Axis) (x : Input) (two : Bool) :=
  match resolve (view k x) two with
  | some ⟨ks,.error e⟩ => decide (ks = prefixTo k ∧ e = Reason.unit k)
  | _ => false

def checks (two : Bool) (k : Axis) (r : Trial) : Bool :=
  usable r.input && match r.stage with
  | .failure => range k r.input two
  | .success t => (invocation k r.input t).test two

structure Rejected (k : Axis) (x : Input) (two : Bool) : Prop where
  alloc : IntlDurationStyles.Allocated .omitted
  reads : Reads k x (prefixTo k)
  selected : Chosen (view k x) two ⟨prefixTo k,.error (.unit k)⟩
  abrupt : RangeFailure

theorem rejected {k x two} (available : usable x = true) (yes : range k x two = true) :
    Rejected k x two := by
  refine ⟨IntlDurationStyles.allocated _,reads k available _,resolved ?_,failure⟩
  cases h : resolve (view k x) two with
  | none => rw [range,h] at yes; cases yes
  | some a =>
    obtain ⟨ks,result⟩ := a
    rw [range,h] at yes
    cases result with
    | ok => cases yes
    | error e =>
      have hit : ks = prefixTo k ∧ e = Reason.unit k := of_decide_eq_true yes
      rw [hit.1,hit.2]

inductive Completed (two : Bool) (k : Axis) (x : Input) : Stage → Prop where
  | success (t : Text) : Reads k x (Intl.Options.names .duration) →
      (invocation k x t).Passed two → Completed two k x (.success t)
  | denied : Rejected k x two → Completed two k x .failure

theorem completed {two k r} (ok : checks two k r = true) : Completed two k r.input r.stage := by
  rw [checks,Bool.and_eq_true] at ok
  obtain ⟨x,s⟩ := r
  cases s with
  | success => exact .success _ (reads _ ok.1 _) (IntlDurationStyles.passed ok.2)
  | failure => exact .denied (rejected ok.1 ok.2)

inductive Series (two : Bool) (k : Axis) : List Trial → Prop where
  | done : Series two k []
  | step : Completed two k a.input a.stage → Series two k rest → Series two k (a::rest)

theorem series {two k xs} (ok : xs.all (checks two k) = true) : Series two k xs := by
  induction xs with
  | nil => exact .done
  | cons a xs ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    exact .step (completed ok.1) (ih ok.2)

end JsProof.Test262.IntlDurationOpts
