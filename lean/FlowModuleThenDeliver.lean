import FlowModuleThenBody

/-! Split iterator wrapping, consumption and reporting into distinct
    reactions. In the counter frame only a successful generator result
    can trigger the final comparison. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.ModuleThenComposition
open ModuleThen (State World View Request Reaction Engine Action)
open ModuleDynamic (returned assertionFailed)
open Async (Outcome)
open Flow.Linear (effect fetch insist machine)
open Flow (Runs)

open ModuleThen (namespaceValue namespaceResult completionResult)

def compare (ok : Bool) : Code Outcome :=
  .read fun s => .write {s with comparisons := ok :: s.comparisons}
    (.done (if ok then returned else assertionFailed))

def count (expected : Values.Datum) : Code Outcome :=
  .read fun s => .write {s with view.comparisons := s.view.comparisons+1}
    (compare (Harness.same (.number (.ofNat s.view.count)) expected))

def deliver (r : Request) (v : Outcome) : ModuleThen.Op → Code Outcome
  | .publish => .read fun s =>
    insist (v == returned && r.noThen s.view.world) (.done namespaceValue)
  | .identity | .returnNamespace | .awaitReturn => .read fun s =>
    insist (v == namespaceValue && r.noThen s.view.world) (.done namespaceValue)
  | .wrap => insist (v == namespaceValue) (.done namespaceResult)
  | .consume =>
    insist (v == if r.program.frame.iterator then namespaceResult else namespaceValue)
      ((process r r.program.body).bind compare)
  | .resume => insist (v == returned || v == assertionFailed) (.done v)
  | .complete => insist (v == returned || v == assertionFailed)
      (.done (if v == returned then completionResult else v))
  | .checkCount expected =>
    if v == assertionFailed then .done v else insist (v == completionResult) (count expected)
  | .notify => insist (v == returned || v == assertionFailed) <|
    .read fun s => .write {s with reports := v :: s.reports} (.done returned)
  | .pass => insist (v == returned) (.done v)

theorem consume_eq (r : Request) (v : Outcome) (s : State) :
    effect (deliver r v .consume) s = ModuleThen.deliver r s v .consume := by
  rw [deliver,ModuleThen.deliver]
  cases v == (if r.program.frame.iterator then namespaceResult else namespaceValue) with
  | false => rfl
  | true =>
    rw [insist,ite_eq_left rfl,Flow.Linear.sequence,process_eq]
    rcases ModuleThen.process r r.program.body s.view with _|⟨u,b⟩ <;> rfl

theorem deliver_eq (r : Request) (v : Outcome) (op : ModuleThen.Op) (s : State) :
    effect (deliver r v op) s = ModuleThen.deliver r s v op := by
  cases op with
  | consume => exact consume_eq ..
  | publish =>
    rw [deliver,effect,ModuleThen.deliver]
    cases (v == returned && r.noThen s.view.world) <;> rfl
  | identity | returnNamespace | awaitReturn =>
    rw [deliver,effect,ModuleThen.deliver]
    cases (v == namespaceValue && r.noThen s.view.world) <;> rfl
  | wrap =>
    rw [deliver,ModuleThen.deliver]
    cases v == namespaceValue <;> rfl
  | resume | complete | notify =>
    rw [deliver,ModuleThen.deliver]
    cases (v == returned || v == assertionFailed) <;> rfl
  | checkCount expected =>
    rw [deliver,ModuleThen.deliver]
    cases v == assertionFailed <;> cases v == completionResult <;> rfl
  | pass =>
    rw [deliver,ModuleThen.deliver]
    cases v == returned <;> rfl

theorem consumed {r : Request} {s t : State} {v out : Outcome}
    (h : Runs machine (deliver r v .consume) s out t) :
    ∃ b, ModuleThen.Processes r r.program.body s.view t.view b ∧
      t.comparisons = b :: s.comparisons ∧
      out = if b then returned else assertionFailed := by
  rw [Flow.Linear.runs_iff,consume_eq] at h
  exact ModuleThen.consume_step h

end JsProof.Test262.ModuleThenComposition
