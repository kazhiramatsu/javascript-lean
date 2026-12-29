import Test262AsyncAtomicWakeChange
import Test262AsyncAtomicRaceMemory

/-!
SC projection of the wait's atomic read, parent mutation and readiness reads. All order-respecting merges preserve the final modified word and the counter. Which value the worker sees depends on its initial read.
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

open AtomicAgent (Merge Together Ordered)
open AsyncAtomicRace (counters)

theorem written (v : View) (little : Bool) (op : Action)
    (zero : (v.data little).read h = 0) :
    ∃ t, Serial v.format (v.data little) (writes v op) h t ∧
      (v.data little).read t = bytesAfter v op := by
  cases op with
  | none => exact ⟨_,.nil,by rw [zero]; cases v <;> rfl⟩
  | some m =>
    have width : (v.data little).width = v.format.width := by cases v <;> rfl
    have checked := (m.checked v).1
    exact ⟨_,.cons zero checked .nil,Record.observes checked width zero⟩

theorem writes_sc (v : View) (op : Action) : Ordered (writes v op) := by
  intro r mem
  cases op with
  | none => cases mem
  | some m =>
    cases mem with
    | head => exact (m.checked v).2.1
    | tail _ bad => cases bad

def dataLog (v : View) (op : Action) : Place → List Record
  | .beforeWait => writes v op ++ [inspected v.layout (bytesAfter v op)]
  | _ => inspected v.layout 0 :: writes v op

def seen (v : View) (op : Action) : Place → Nat
  | .beforeWait => bytesAfter v op
  | _ => 0

theorem interpreted (v : View) (op : Action) (place : Place) :
    v.format.interpret (seen v op place) = observed op place := by
  cases place with
  | beforeWait => exact decoded v op
  | _ =>
    change v.format.interpret 0 = 0
    cases v <;> rfl

theorem logged (v : View) (little : Bool) (op : Action) (place : Place) :
    ∃ t, Serial v.format (v.data little) (dataLog v op place) zeros t ∧
      (v.data little).read t = bytesAfter v op := by
  have zero : (v.data little).read zeros = 0 :=
    Objects.DataViews.pack_zero (fun _ => rfl) _ _ _
  obtain ⟨t,write,word⟩ := written v little op zero
  refine ⟨t,?_,word⟩
  cases place with
  | beforeWait =>
    cases op with
    | none =>
      cases write
      exact .cons word ⟨.read,rfl⟩ .nil
    | some m =>
      cases write with | cons prior valid next =>
        cases next
        exact .cons prior valid (.cons word ⟨.read,rfl⟩ .nil)
  | _ => exact .cons zero ⟨.read,rfl⟩ write

theorem serial (v : View) (op : Action) (place : Place) : Ordered (dataLog v op place) := by
  intro r mem
  cases place with
  | beforeWait =>
    rcases List.mem_append.mp mem with left | right
    · exact writes_sc _ _ _ left
    · cases right with
      | head => rfl
      | tail _ bad => cases bad
  | _ =>
    cases mem with
    | head => rfl
    | tail _ rest => exact writes_sc _ _ _ rest

theorem physical (v : View) (little : Bool) (op : Action) (place : Place)
    (weave : Merge (dataLog v op place) (counters v polls) order) :
    ∃ t, Together v.format (v.data little) (v.counter little) order zeros t ∧
      (v.data little).read t = bytesAfter v op ∧
      v.format.interpret ((v.data little).read t) = result op ∧
      (v.counter little).read t = 1 := by
  obtain ⟨l,left,w⟩ := logged v little op place
  obtain ⟨r,right,count⟩ := AsyncAtomicRace.counter v little polls
  obtain ⟨t,both,first,second⟩ := weave.interleave
    (AtomicAgent.separate v little).1 (AtomicAgent.separate v little).2 left right
    (serial v op place) (AsyncAtomicRace.sequential _ _) rfl rfl
    (by cases v <;> rfl) (by cases v <;> rfl)
  exact ⟨t,both,first.trans w,by rw [first,w,decoded],second.trans count⟩

end JsProof.Test262.AsyncAtomicWake
