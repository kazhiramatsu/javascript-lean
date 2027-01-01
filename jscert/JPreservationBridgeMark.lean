import JPreservationSwitchEntry
import JPreservationBridgeOuterEntry

/-!
A case contributes its last expression, optionally followed by an
unlabelled transfer. The internal empty slot is retained only until
the semantics calls for an undefined payload. A Mark carries enough
evidence to materialize its exact typed result at any live state.
-/
namespace JsProof.JSCert.Typed.Invariant.Script.Comparison.Cases
open Concrete Total Window Control
open JsProof.Test262
open JsProof.Test262.Completions (Scalar)
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

attribute [local irreducible] JsProof.JSCert.Concrete.op

open JsProof.Test262.Completions.Flow (Statement)
open JsProof.Test262.Runtime (Lexeme)
open Total.Heap
open JsProof.Test262.Completions.Flow (evaluate Listed)
open JsProof.Test262.Completions (Assertion Observation World)

open JsProof.Test262.Completions (Completion Exit Event returned)
open JsProof.Test262.Completions.Flow (driver)
open Series (Plan)
variable {cfg : Input} {st : St} {cx : Ctx}
open Posted (Jump)
open Statements (Component Grammar Law Linked)
open Switch (Exact)
open JsProof.Test262.Completions.Flow (evaluation_grows)

structure Start (cfg : Input) (st : St) (cx : Ctx) : Prop where
  bridge : Projects (Execution.Derives cfg)
  state : StateOK st.val
  context : Context st.val cx.val

inductive Mode where
  | ordinary
  | stop
  | more
  deriving DecidableEq

def Mode.exit : Mode → Exit
  | .ordinary => .normal
  | .stop => .stop none
  | .more => .next none

structure Mark where
  mode : Mode
  value : Option Scalar
  safe : ∀ s, Sequence.Saved s (slot value)

def keep (a : Arm) (k : Mode := .ordinary) : Mark := ⟨k,output a,saved a⟩

def blank := keep []

def Mark.finish (m : Mark) : Mark :=
  {m with mode := if m.mode = .stop then .ordinary else m.mode}

def Mark.completion (m : Mark) : Completions.Completion := ⟨m.mode.exit,m.value⟩
def Mark.result (m : Mark) := encode m.completion

def Mark.next (a b : Mark) : Mark :=
  if a.mode = .ordinary then
    ⟨b.mode,b.value.or a.value,fun s => by
      cases h : b.value with
      | none => exact a.safe s
      | some v => have hb := b.safe s; rw [h] at hb; exact hb⟩
  else a

theorem Mark.skip (a b : Mark) (leaves : a.mode ≠ .ordinary) : a.next b = a := by
  rw [next,ite_eq_right leaves]

theorem Mark.step (a b : Mark) (normal : a.mode = .ordinary) :
    (a.next b).mode = b.mode ∧ (a.next b).value = b.value.or a.value := by
  rw [next,ite_eq_left normal]
  exact ⟨rfl,rfl⟩

theorem Mark.left (a : Mark) : blank.next a = a := by
  cases a with | mk k v _ => cases v <;> rfl

theorem Mark.right (a : Mark) : a.next blank = a := by
  cases a with | mk k v _ => cases k <;> rfl

theorem Mark.assoc (a b c : Mark) : (a.next b).next c = a.next (b.next c) := by
  obtain ⟨i,x,_⟩ := a
  obtain ⟨j,y,_⟩ := b
  obtain ⟨k,z,_⟩ := c
  cases i <;> cases j <;> cases z <;> rfl

theorem Mark.append (a b : Mark) :
    (a.next b).completion = Completions.append a.completion b.completion := by
  obtain ⟨i,x,_⟩ := a
  obtain ⟨j,y,_⟩ := b
  cases i <;> cases y <;> rfl

theorem Mark.normal_result (m : Mark) (normal : m.mode = .ordinary) :
    m.result = Concrete.result "normal" (slot m.value) := by
  rw [result,completion,normal]
  rfl

theorem Mark.valid (m : Mark) (s : T) : Result s m.result := by
  rw [result,completion]
  cases m.mode
  · exact .normal (m.safe s).normal
  · exact .stopped (m.safe s) (.inl rfl)
  · exact .continued (m.safe s) (.inl rfl)

def Mark.out (m : Mark) (s : St) (ok : StateOK s.val) : Out :=
  terminal s m.result ok (m.valid s.val)

def Mark.hold (m : Mark) (s : St) (ok : StateOK s.val) : Switch.Saved :=
  ⟨slot m.value,(m.safe s.val).normal.typed ok⟩

theorem Mark.report (m : Mark) (ok : StateOK st.val) :
    Switch.Report st (m.out st ok) m.result := ⟨ok,m.valid _,rfl⟩

theorem Mark.regular (m : Mark) (ok : StateOK st.val) (normal : m.mode = .ordinary) :
    Switch.Regular st (m.out st ok) (m.hold st ok) := by
  have h := m.report ok
  rw [m.normal_result normal] at h
  exact h

theorem Mark.jump (m : Mark) (ok : StateOK st.val) (leave : m.mode ≠ .ordinary) :
    Switch.Transfer st (m.out st ok) m.result := by
  refine ⟨m.report ok,?_,?_⟩
  · intro ordinary
    have key := (is_normal m.completion).mp ordinary
    rw [completion] at key
    cases h : m.mode <;> rw [h] at key <;> first | contradiction | exact leave h
  · rw [result,completion]
    cases m.mode
    · exact (by decide : "restype_normal" ≠ "restype_throw")
    · exact (by decide : "restype_break" ≠ "restype_throw")
    · exact (by decide : "restype_continue" ≠ "restype_throw")

theorem Mark.updated (a b : Mark) (normal : a.mode = .ordinary) :
    slot (a.next b).value = Loop.update (slot a.value) (Concrete.result "normal" (slot b.value)) := by
  rw [(a.step b normal).2]
  cases b.value <;> rfl

theorem Mark.filled (a b : Mark) (normal : a.mode = .ordinary) :
    (a.next b).result = Sequence.fill (slot a.value) b.result := by
  rw [result,result,completion,completion,(a.step b normal).1,(a.step b normal).2]
  exact (Posted.fill_result _ _ _).symm

end JsProof.JSCert.Typed.Invariant.Script.Comparison.Cases
