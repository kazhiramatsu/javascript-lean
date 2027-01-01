import JPreservationBridgeCountdownRead

/-!
Build the parse-entry table solely from the recovered source texts. Equal
source inputs determine equal plans even when assertions are repeated.
-/
namespace JsProof.JSCert.Typed.Invariant.Script.Comparison.Countdown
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

open Property (admits)
variable {p : Program}

def select (strict : Bool) (a : Assertion) : Option Program :=
  if a.sink = .direct then
    (decode strict a.text).filter fun p => admits p.word
  else none

def allAgreement (strict : Bool) (a : Assertion) :=
  (select strict a).map fun p => p.body.mark.value.isSome

def covered (strict : Bool) (tests : List Assertion) :=
  tests.all fun a => (allAgreement strict a).isSome

theorem selected (h : select strict a = some p) :
    a.sink = .direct ∧ decode strict a.text = some p ∧ admits p.word = true := by
  unfold select at h
  split at h
  · next ok => exact ⟨ok,Option.filter_eq_some_iff.mp h⟩
  · cases h

theorem Program.agreement (p : Program) :
    p.old.datum = p.modern.datum ↔ p.body.mark.value.isSome = true := by
  unfold old modern
  cases p.body.mark.value with
  | none => exact ⟨fun bad => (p.prior.defined bad).elim,fun bad => by cases bad⟩
  | some _ => exact ⟨fun _ => rfl,fun _ => rfl⟩

def configuration (base : Input) (strict : Bool) : List Assertion → Input
  | [] => base
  | a :: rest =>
    let tail := configuration base strict rest
    match select strict a with
    | some p => ⟨(units a.text,flag strict,some (Series.top strict p.code)) :: tail.parses⟩
    | none => tail

def ListedInputs (strict : Bool) (cfg : Input) (tests : List Assertion) : Prop :=
  ∀ {a p}, a ∈ tests → select strict a = some p →
    parseEntry cfg (units a.text) (flag strict) = some (some (Series.top strict p.code))

theorem configured (base : Input) (strict : Bool) (tests : List Assertion) :
    ListedInputs strict (configuration base strict tests) tests := by
  induction tests with
  | nil => intro a p atIndex; cases atIndex
  | cons first rest ih =>
    intro a p atIndex hit
    rw [configuration]
    cases firstHit : select strict first with
    | none =>
      cases atIndex with
      | head => rw [hit] at firstHit; cases firstHit
      | tail _ member => exact ih member hit
    | some head =>
      by_cases same : units a.text = units first.text
      · have raw : a.text = first.text :=
          Values.Datum.text.inj (Objects.Value.primitive.inj (T.val.inj same))
        have read := (selected hit).2.1
        rw [raw] at read
        have samePlan := Option.some.inj (read.symm.trans (selected firstHit).2.1)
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

end JsProof.JSCert.Typed.Invariant.Script.Comparison.Countdown
