import Test262AsyncAtomicWakeClock

/-!
Eight atomic accesses plus the absence of an operation. Reading zero and one with and preserves zero. Subtraction stores the signed interpretation of the all-ones word. None of these operations performs a notification.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncAtomicWake
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number Datum)
open AtomicAccess (Read)
open Objects.DataViews (Format Span Bytes zeros residue)
open AtomicCell (Scalar Step Reply Record Serial Transfer)
open AtomicAgent (View)
open AtomicImmediate (area fmt inspected)
open AtomicNotify (Effect Waiter)
open AsyncAtomicNotify (sleeper notifiedText)
open AsyncAtomicAgent (Ledger message unit)
open Async (Outcome)
open AtomicWaitGate (Layout)
open AsyncAtomicExpiry (expired)

/-- The parent's only data access. All operations are atomic, returning
the old value except that store returns the converted input. -/
inductive Mutation where
  | add | band | compare | exchange | bor | store | sub | bxor
  deriving Repr, Lean.ToExpr, DecidableEq

abbrev Action := Option Mutation

def Mutation.step (m : Mutation) (v : View) : Step :=
  match m with
  | .add => .arithmetic false (v.word 1)
  | .band => .bit .band (v.word 1)
  | .compare => .compare (v.word 0) (v.word 1)
  | .exchange => .exchange (v.word 1)
  | .bor => .bit .bor (v.word 1)
  | .store => .write true (v.word 10)
  | .sub => .arithmetic true (v.word 1)
  | .bxor => .bit .bxor (v.word 1)

def Mutation.answer : Mutation → Int
  | .store => 10
  | _ => 0

def Mutation.value : Mutation → Int
  | .store => 10
  | .band => 0
  | .sub => -1
  | _ => 1

def Mutation.entry (m : Mutation) (v : View) : Record :=
  ⟨⟨m.step v,.discard⟩,0,
    ⟨if m = .store then .write else .modify,m.answer,residue v.format.width m.value⟩⟩

theorem Mutation.checked (m : Mutation) (v : View) :
    (m.entry v).Checked v.format ∧ (m.step v).atomic = true ∧
      v.format.box (m.entry v).reply.result = (v.word m.answer).value ∧
      v.format.interpret (m.entry v).reply.word = m.value := by
  cases m <;> cases v <;>
    exact ⟨⟨AtomicCell.transfer_iff.mp (by kernel_rfl),rfl⟩,rfl,rfl,by kernel_rfl⟩

theorem Mutation.access (m : Mutation) (v : View) :
    AtomicAccess.access (m.step v).operation v.layout.target AtomicCell.firstIndex () =
      (.ok ⟨v.layout.fixed.record,0,0⟩,()) := by
  cases m <;> cases v <;> rfl

def writes (v : View) : Action → List Record
  | none => []
  | some m => [m.entry v]

def result : Action → Int
  | none => 0
  | some m => m.value

def bytesAfter (v : View) (op : Action) := residue v.format.width (result op)

theorem decoded (v : View) (op : Action) : v.format.interpret (bytesAfter v op) = result op := by
  cases op with
  | none => cases v <;> rfl
  | some m => exact (m.checked v).2.2.2

theorem changed_iff (op : Action) :
    result op ≠ 0 ↔ op ≠ none ∧ op ≠ some .band := by
  cases op with
  | none => decide
  | some m => cases m <;> decide

theorem access (v : View) :
    AtomicAccess.access .waitAsync v.layout.target AtomicCell.firstIndex () =
      (.ok ⟨v.layout.fixed.record,0,0⟩,()) ∧
    AtomicAccess.access .notify v.layout.target AtomicCell.firstIndex () =
      (.ok ⟨v.layout.fixed.record,0,0⟩,()) := by
  cases v <;> exact ⟨rfl,rfl⟩

inductive Place where
  | beforeWait | asleep | afterTimeout
  deriving Repr, Lean.ToExpr, DecidableEq

def observed (op : Action) : Place → Int
  | .beforeWait => result op
  | _ => 0

def mismatch (op : Action) (place : Place) := observed op place ≠ 0

theorem mismatch_iff (op : Action) (place : Place) :
    mismatch op place ↔ place = .beforeWait ∧ op ≠ none ∧ op ≠ some .band := by
  cases place with
  | beforeWait => exact ⟨fun h => ⟨rfl,(changed_iff op).mp h⟩,fun h => (changed_iff op).mpr h.2⟩
  | asleep | afterTimeout =>
    exact ⟨fun ne => False.elim (ne rfl),fun h => by cases h.1⟩

theorem early (op : Action) (place : Place) (ne : mismatch op place) :
    AtomicImmediate.choose 0 (observed op place) (AtomicImmediate.clamp limit) =
      some .mismatch := by
  rw [AtomicImmediate.choose,ite_eq_left (Ne.symm ne)]

theorem enrols (op : Action) (place : Place) (eq : ¬mismatch op place) :
    observed op place = 0 ∧
    AtomicImmediate.choose 0 (observed op place) (AtomicImmediate.clamp limit) = none ∧
    AtomicImmediate.clamp limit = .positive limit := by
  have zero : observed op place = 0 := by
    by_cases value : observed op place = 0
    · exact value
    · exact False.elim (eq value)
  rw [zero]
  exact ⟨rfl,rfl,rfl⟩

end JsProof.Test262.AsyncAtomicWake
