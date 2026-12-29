import Test262AsyncAtomicRace
import ObjectArraySortDecorate

/-!
Wait-list order, job execution order and report order are independent. Both report permutations sort lexicographically to the same dense string list.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncAtomicPair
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
open AsyncAtomicRace (Clock Serviced Polling Repeated First applySchedule clear pending sent notify Cut)

inductive Agent where
  | a | b
  deriving Lean.ToExpr, DecidableEq, Repr

def Agent.id : Agent → Nat
  | .a => 1
  | .b => 2

def Agent.other : Agent → Agent
  | .a => .b
  | .b => .a

theorem Agent.swap (x : Agent) : x.other.other = x := by cases x <;> rfl

def Agent.label : Agent → Text
  | .a => [65,32]
  | .b => [66,32]

def Agent.message (x : Agent) := x.label ++ notifiedText

def sequence (first : Agent) : List Text := [first.message,first.other.message]

def boxed (s : Text) := Objects.Value.primitive (.text s)

def textual : Objects.ArraySort.Keyer
  | .primitive (.text x) => some (.text x)
  | _ => none

def ordered (xs : List Text) :=
  Objects.ArraySort.sorted textual (xs.map boxed)

theorem messages (first : Agent) :
    ordered (sequence first) = some ((sequence .a).map boxed) := by
  cases first <;> kernel_rfl

theorem stable (first : Agent) :
    Objects.ArraySort.Ordered textual ((sequence first).map boxed) ((sequence .a).map boxed) :=
  Objects.ArraySort.sorted_iff.mp (messages first)

theorem sorted_iff (first : Agent) :
    Objects.ArraySort.Ordered textual ((sequence first).map boxed) result ↔
      result = (sequence .a).map boxed :=
  ⟨fun ok => Option.some.inj ((Objects.ArraySort.sorted_iff.mpr ok).symm.trans (messages first)),
   fun eq => eq.symm ▸ stable first⟩

inductive Lag where
  | neither | second | both
  deriving Lean.ToExpr, DecidableEq, Repr

def before (x : Agent) : Lag → List Nat
  | .neither => [x.id,x.other.id]
  | .second => [x.id]
  | .both => []

def after (x : Agent) : Lag → List Nat
  | .neither => []
  | .second => [x.other.id]
  | .both => [x.id,x.other.id]

theorem members (x : Agent) (lag : Lag) :
    before x lag ++ after x lag = [x.id,x.other.id] := by
  cases lag <;> rfl

theorem distant (x : Agent) : 0 ≠ x.id := by cases x <;> decide

theorem remote (x : Agent) (lag : Lag) : AsyncAtomicRace.owner 0 (before x lag) := by
  intro id mem
  cases lag with
  | both => cases mem
  | second =>
    cases mem with
    | head => exact distant x
    | tail _ more => cases more
  | neither =>
    cases mem with
    | head => exact distant x
    | tail _ more =>
      cases more with
      | head => exact distant x.other
      | tail _ none => cases none

def wake (first : Agent) (lag : Lag) :=
  notify 0 0 (.finite 2) (before first lag) (after first lag) clear

theorem all_waiters (first : Agent) (lag : Lag) :
    Cut clear (wake first lag).2 0 (before first lag) (after first lag) (wake first lag).1 :=
  AsyncAtomicRace.at_cut (key := 0) (c := .finite 2) clear rfl (remote first lag) _
    (by cases lag <;> rfl)

theorem wakes_iff (first : Agent) (lag : Lag) :
    (wake first lag).1 = 2 ↔ lag = .neither := by
  have all := (all_waiters first lag).all_iff
  rw [members] at all
  change (wake first lag).1 = 2 ↔ after first lag = [] at all
  rw [all]
  cases lag <;> simp only [after,List.cons_ne_nil,reduceCtorEq,eq_self]

theorem full (first : Agent) :
    (wake first .neither).1 = 2 ∧
    (wake first .neither).2.waiting 0 = [] ∧
    (wake first .neither).2.events = [sent first.id,sent first.other.id] := by
  have cut := all_waiters first .neither
  exact ⟨cut.count,cut.waiting,cut.jobs⟩

theorem one (first : Agent) :
    (wake first .second).1 = 1 ∧
    (wake first .second).2.waiting 0 = [pending first.other.id] ∧
    (wake first .second).2.events = [sent first.id] := by
  have cut := all_waiters first .second
  exact ⟨cut.count,cut.waiting,cut.jobs⟩

theorem none_seen (first : Agent) :
    (wake first .both).1 = 0 ∧
    (wake first .both).2.waiting 0 = [pending first.id,pending first.other.id] ∧
    (wake first .both).2.events = [] := by
  have cut := all_waiters first .both
  exact ⟨cut.count,cut.waiting,cut.jobs⟩

end JsProof.Test262.AsyncAtomicPair
