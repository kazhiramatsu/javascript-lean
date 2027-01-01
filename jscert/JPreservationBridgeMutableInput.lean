import JPreservationBridgeMutableRead

/-!
Only strict direct assertions enter this profile. Use a single parser
configuration for the entire sequence. Repeating the same source
string cannot select another annotated program, even in the presence
of pre-existing entries in the base configuration.
-/
namespace JsProof.JSCert.Typed.Invariant.Script.Comparison.Mutable
open Concrete Total Window Control
open JsProof.Test262
open JsProof.Test262.Completions (Scalar Assertion Observation World Completion Event returned)
open JsProof.Test262.Completions.Flow (Statement evaluate Listed driver)
open JsProof.Test262.Runtime (Lexeme)
open Cases
open Switch (Exact)
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false
attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Input} {st mid post : St} {cx : Ctx} {strict : Bool} {a : Assertion}

variable {tests : List Assertion} {p : Counter}

def select (strict : Bool) (a : Assertion) :=
  if strict = true ∧ a.sink = .direct then decode strict a.text else none

def allAgreement (strict : Bool) (a : Assertion) :=
  (select strict a).map fun p => p.finish.value.isSome

def covered (strict : Bool) (tests : List Assertion) :=
  tests.all fun a => (allAgreement strict a).isSome

theorem selected (h : select strict a = some p) :
    strict = true ∧ a.sink = .direct ∧ decode true a.text = some p := by
  unfold select at h
  split at h
  · next ok => exact ⟨ok.1,ok.2,by rw [← ok.1]; exact h⟩
  · cases h

theorem Counter.agreement (p : Counter) :
    p.old.datum = p.modern.datum ↔ p.finish.value.isSome = true := by
  unfold old modern
  cases p.finish.value with
  | none => exact ⟨fun bad => (p.prior.defined bad).elim,fun bad => by cases bad⟩
  | some _ => exact ⟨fun _ => rfl,fun _ => rfl⟩

def configuration (base : Input) : List Assertion → Input
  | [] => base
  | a :: rest =>
    let tail := configuration base rest
    match select true a with
    | some p => ⟨(units a.text,flag true,some (Series.top true p.code)) :: tail.parses⟩
    | none => tail

def ListedInputs (cfg : Input) (tests : List Assertion) : Prop :=
  ∀ {a p}, a ∈ tests → select true a = some p →
    parseEntry cfg (units a.text) (flag true) = some (some (Series.top true p.code))

theorem configured (base : Input) (tests : List Assertion) :
    ListedInputs (configuration base tests) tests := by
  induction tests with
  | nil => intro a p atIndex; cases atIndex
  | cons first rest ih =>
    intro a p atIndex hit
    rw [configuration]
    cases firstHit : select true first with
    | none =>
      cases atIndex with
      | head => rw [hit] at firstHit; cases firstHit
      | tail _ member => exact ih member hit
    | some head =>
      by_cases same : units a.text = units first.text
      · have raw : a.text = first.text :=
          Values.Datum.text.inj (Objects.Value.primitive.inj (T.val.inj same))
        have read := (selected hit).2.2
        rw [raw] at read
        have samePlan := Option.some.inj (read.symm.trans (selected firstHit).2.2)
        rw [samePlan,same]
        simp only [parseEntry,List.find?_cons,(T.beq_iff _ _).mpr rfl,Bool.and_self]
        rfl
      · have tail : a ∈ rest := by
          cases atIndex with
          | head => exact False.elim (same rfl)
          | tail _ mem => exact mem
        have miss : (units first.text == units a.text) = false :=
          Bool.eq_false_iff.mpr fun eq => same (((T.beq_iff _ _).mp eq).symm)
        have ok := ih tail hit
        simp only [parseEntry,List.find?_cons,miss,Bool.false_and]
        exact ok

end JsProof.JSCert.Typed.Invariant.Script.Comparison.Mutable
