import Test262AtomicSuspendQueue
import Test262AsyncAtomicWakeRead
import Test262AsyncAtomicWakeObservation

/-!
Use the literal hexadecimal store operand from the blocking Scripts. Its return value and its effect on memory differ from the waitAsync variant. All other actions reuse the original mutation semantics. Only the zero comparison agrees for the whole operation family.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AtomicSleep
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number Datum)
open AtomicAccess (Read)
open Objects.DataViews (Format Span Bytes zeros residue)
open AtomicCell (Scalar Record Serial)
open AtomicImmediate (inspected Answer)
open AtomicAgent (View Steps)
open AtomicNotify (Effect Waiter)
open AtomicSuspend (admit resume2023 expiration syncTail2025 notified)
open AsyncAtomicWake (Action Mutation Store Actions Place fresh
  Clock Sample Measured limit branch branch_iff Branch reports traffic finish)
open AsyncAtomicExpiry (expired)
open AsyncAtomicWake (called saved)

open AtomicAgent (Ordered)
open AtomicCell (Step)

def hexWord : Nat := 0x111111

theorem hex_value : hexWord = 16^5 + 16^4 + 16^3 + 16^2 + 16 + 1 ∧
    hexWord = 1118481 ∧ hexWord < 2^31 := ⟨rfl,rfl,by decide⟩

def step (v : View) (m : Mutation) : Step :=
  if m = .store then .write true (v.word hexWord) else m.step v

def value (m : Mutation) : Int := if m = .store then hexWord else m.value

def replyValue (m : Mutation) : Int := if m = .store then hexWord else m.answer

def entry (v : View) (m : Mutation) : Record :=
  if m = .store then ⟨⟨step v m,.discard⟩,0,⟨.write,hexWord,residue v.format.width hexWord⟩⟩
  else m.entry v

theorem checked (v : View) (m : Mutation) :
    (entry v m).Checked v.format ∧ (entry v m).call.step.atomic = true ∧
    v.format.box (entry v m).reply.result = (v.word (replyValue m)).value ∧
    v.format.interpret (entry v m).reply.word = value m ∧
    (entry v m).call.step = step v m := by
  by_cases store : m = .store
  · subst m
    cases v <;> exact ⟨⟨AtomicCell.transfer_iff.mp (by kernel_rfl),rfl⟩,rfl,rfl,by kernel_rfl,rfl⟩
  · obtain ⟨valid,sc,boxed,decoded⟩ := m.checked v
    rw [entry,ite_eq_right store,step,ite_eq_right store,replyValue,ite_eq_right store,value,
      ite_eq_right store]
    exact ⟨valid,sc,boxed,decoded,rfl⟩

def writes (v : View) : Action → List Record
  | none => []
  | some m => [entry v m]

def result : Action → Int
  | none => 0
  | some m => value m

def bytesAfter (v : View) (op : Action) := residue v.format.width (result op)

theorem decoded (v : View) (op : Action) : v.format.interpret (bytesAfter v op) = result op := by
  cases op with
  | none => cases v <;> rfl
  | some m =>
    have same := (checked v m).2.2.2.1
    cases m <;> exact same

theorem changed_iff (op : Action) :
    result op ≠ 0 ↔ op ≠ none ∧ op ≠ some .band := by
  cases op with
  | none => decide
  | some m => cases m <;> decide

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

instance mismatchDecidable (op : Action) (place : Place) : Decidable (mismatch op place) :=
  inferInstanceAs (Decidable (observed op place ≠ 0))

def status (op : Action) (place : Place) : Answer :=
  if mismatch op place then .mismatch else .timed

theorem same_outcome (op : Action) (place : Place) :
    status op place = AsyncAtomicWake.status op place := by
  rw [status,AsyncAtomicWake.status]
  have same := (mismatch_iff op place).trans (AsyncAtomicWake.mismatch_iff op place).symm
  split
  next bad => exact (ite_eq_left (same.mp bad)).symm
  next ok => exact (ite_eq_right (fun bad => ok (same.mpr bad))).symm

theorem timeout_iff (op : Action) (place : Place) :
    status op place = .timed ↔ ¬ (place = .beforeWait ∧ op ≠ none ∧ op ≠ some .band) := by
  rw [same_outcome,AsyncAtomicWake.timeout_iff]

theorem written (v : View) (little : Bool) (op : Action)
    (zero : (v.data little).read h = 0) :
    ∃ t, Serial v.format (v.data little) (writes v op) h t ∧
      (v.data little).read t = bytesAfter v op := by
  cases op with
  | none => exact ⟨_,.nil,by rw [zero]; cases v <;> rfl⟩
  | some m =>
    have width : (v.data little).width = v.format.width := by cases v <;> rfl
    have check := (checked v m).1
    cases m <;> exact ⟨_,.cons zero check .nil,Record.observes check width zero⟩

theorem writes_sc (v : View) (op : Action) : Ordered (writes v op) := by
  intro r mem
  cases op with
  | none => cases mem
  | some m =>
    cases mem with
    | head => exact (checked v m).2.1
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


def issue (v : View) (little : Bool) (op : Action) (s t : Store) :=
  Actions v.format (v.data little) s (writes v op) t

theorem changed (v : View) (little : Bool) (op : Action) (s : Store)
    (zero : (v.data little).read s.extra = 0) :
    ∃ t, issue v little op s t ∧ (v.data little).read t.extra = bytesAfter v op := by
  obtain ⟨_,bytes,last⟩ := written v little op zero
  exact ⟨_,AsyncAtomicWake.applySerial (s := s) bytes (writes_sc v op),last⟩

theorem issue.read (act : issue v little op s t) (zero : (v.data little).read s.extra = 0) :
    (v.data little).read t.extra = bytesAfter v op := by
  obtain ⟨_,path,last⟩ := written v little op zero
  rw [act.frame.1.deterministic path,last]

end JsProof.Test262.AtomicSleep
