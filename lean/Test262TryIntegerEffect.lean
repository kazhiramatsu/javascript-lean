import Test262TryIntegerFloor
import ObjectErrorText
import Test262GeneratorMetaProbe

/-!
A missing identifier aborts the right-hand side before either concatenation or assignment. A false test expectation may be caught by this very handler. Even then its prior write and test failure remain observable. The symbolic reference-text cell can be instantiated with any implementation message.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TryInteger
open Values (Number Text)
open GeneratorMeta (ascii key)

inductive Fault where
  | undef
  | missing
  | testFailure
  deriving DecidableEq

inductive Write where
  | number (n : Number)
  | referenceText
  | testText
  deriving DecidableEq

def Write.value (message testMessage : Text) : Write → Objects.Value
  | .number n => .primitive (.number n)
  | .referenceText => .primitive (.text (Objects.ErrorText.join (ascii "ReferenceError") message))
  | .testText => .primitive (.text testMessage)

def Write.instance (message testMessage : Text) (prototype : Nat) (w : Write) : Objects.Object :=
  { prototype := some prototype
    properties := [(key "value",.fresh (w.value message testMessage))] }

theorem property (message testMessage prototype w) :
    (Write.instance message testMessage prototype w).own (key "value") =
    some (.data (w.value message testMessage) true true true) := rfl

structure Effects where
  writes : List Write := []
  caught : Option Fault := none
  failed : Nat := 0

def fail (s : Effects) : TryFlow.Outcome Effects Fault :=
  (.thrown .testFailure,{s with failed := s.failed + 1})

def body (n : Number) (bad expected : Bool) : TryFlow.Action Effects Fault := fun s =>
  if bad then some (.thrown .missing,s)
  else
    let t := {s with writes := .number n::s.writes}
    if expected then some (fail t) else some (.normal (some .undef),t)

def handle (expected : Bool) : TryFlow.Handler Effects Fault := fun error s => do
  let value ← match error with
    | .missing => some Write.referenceText
    | .testFailure => some .testText
    | .undef => none
  let t := {s with caught := some error,writes := value::s.writes}
  if expected then pure (.normal (some .undef),t) else pure (fail t)

def executes (n : Number) (bad expected : Bool) :=
  TryFlow.run .undef (body n bad expected) (some (handle expected)) none {}

def Execution (n : Number) (bad expected : Bool) :=
  TryFlow.Execution .undef (body n bad expected) (some (handle expected)) none {}

def finalWrite (n : Number) (bad : Bool) : Write :=
  if bad then .referenceText else .number n

def clean (n : Number) (bad : Bool) : Effects :=
  {writes := [finalWrite n bad], caught := if bad then some .missing else none}

theorem enters_empty (n : Number) (flag : Bool) (s : Effects) :
    body n true flag s = some (.thrown .missing,s) := rfl

theorem caught_error (n : Number) : Execution n true true
    (.normal (some .undef),clean n true) := TryFlow.run_iff.mp rfl

theorem silent_failure (n : Number) : Execution n false true
    (.normal (some .undef),⟨[.testText,.number n],some .testFailure,1⟩) :=
  TryFlow.run_iff.mp rfl

theorem escapes (n : Number) : Execution n true false
    (.thrown .testFailure,⟨[.referenceText],some .missing,1⟩) :=
  TryFlow.run_iff.mp rfl

theorem success_iff {n bad expected out} :
    (Execution n bad expected (.normal (some .undef),out) ∧ out.failed = 0) ↔
    bad = expected ∧ out = clean n bad := by
  unfold Execution
  rw [←TryFlow.run_iff]
  constructor
  · rintro ⟨hit,cleaned⟩
    cases bad <;> cases expected <;> cases hit
    · exact ⟨rfl,rfl⟩
    · cases cleaned
    · exact ⟨rfl,rfl⟩
  · rintro ⟨rfl,rfl⟩
    cases bad <;> exact ⟨rfl,rfl⟩

def commit (n : Number) (bad expected : Bool) : Option Write := do
  let (.normal (some .undef),s) ← executes n bad expected | none
  guard (decide (s.failed = 0))
  s.writes.head?

theorem commit_iff {n bad expected w} :
    commit n bad expected = some w ↔
    ∃ s, Execution n bad expected (.normal (some .undef),s) ∧
      s.failed = 0 ∧ s.writes = [w] := by
  constructor
  · intro ok
    cases bad <;> cases expected <;> cases ok <;>
      exact ⟨_,TryFlow.run_iff.mp rfl,rfl,rfl⟩
  · rintro ⟨s,hit,none,one⟩
    have h := success_iff.mp ⟨hit,none⟩
    obtain ⟨rfl,rfl⟩ := h
    cases bad <;> cases one <;> rfl

end JsProof.Test262.TryInteger
