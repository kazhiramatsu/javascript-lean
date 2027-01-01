import JPreservationBridgePersistentStart
import JPreservationBridgeMutableInput

/-!
Build a single ES5 eval parse table for all non-strict calls. Two
occurrences of identical text must decode to the same program even if
their initial property tables and initializer effects differ.
-/
namespace JsProof.JSCert.Typed.Invariant.Script.Comparison.Persistent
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

open Total.Heap
open Local (Parsed)
open Comparison.Mutable (Counter request)
open Property (Table Frame Current root caller readOwn admits admitted)
variable {base : St} {src : E .t_string} {file : Prog} {out : Out} {p : Counter}
  {item : Objects.Value} {word : Values.Text}

def select (strict : Bool) (a : Assertion) : Option Counter :=
  if strict = false ∧ a.sink = .direct then
    (Comparison.Mutable.decode false a.text).filter fun p => admits (field p)
  else none

def allAgreement (strict : Bool) (a : Assertion) :=
  (select strict a).map fun p => p.finish.value.isSome

def covered (strict : Bool) (tests : List Assertion) :=
  tests.all fun a => (allAgreement strict a).isSome

theorem selected (h : select strict a = some p) :
    strict = false ∧ a.sink = .direct ∧
      Comparison.Mutable.decode false a.text = some p ∧ admits (field p) = true := by
  unfold select at h
  split at h
  · next ok => exact ⟨ok.1,ok.2,Option.filter_eq_some_iff.mp h⟩
  · cases h

def configuration (base : Input) : List Assertion → Input
  | [] => base
  | a :: rest =>
    let tail := configuration base rest
    match select false a with
    | some p => ⟨(units a.text,flag false,some (Series.top false p.code)) :: tail.parses⟩
    | none => tail

def ListedInputs (cfg : Input) (tests : List Assertion) : Prop :=
  ∀ {a p}, a ∈ tests → select false a = some p →
    parseEntry cfg (units a.text) (flag false) = some (some (Series.top false p.code))

theorem configured (base : Input) (tests : List Assertion) :
    ListedInputs (configuration base tests) tests := by
  induction tests with
  | nil => intro a p atIndex; cases atIndex
  | cons first rest ih =>
    intro a p atIndex hit
    rw [configuration]
    cases firstHit : select false first with
    | none =>
      cases atIndex with
      | head => rw [hit] at firstHit; cases firstHit
      | tail _ member => exact ih member hit
    | some head =>
      by_cases same : units a.text = units first.text
      · have raw : a.text = first.text :=
          Values.Datum.text.inj (Objects.Value.primitive.inj (T.val.inj same))
        have read := (selected hit).2.2.1
        rw [raw] at read
        have samePlan := Option.some.inj (read.symm.trans (selected firstHit).2.2.1)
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

end JsProof.JSCert.Typed.Invariant.Script.Comparison.Persistent
