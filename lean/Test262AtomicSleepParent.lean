import Test262AtomicSleepMemory

/-!
The parent uses blocking getReport. Duration is a transport string converted back to a Number for the relational check. A failure there leaves the status unread even if the worker has already sent both messages.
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

open AsyncAtomicWake (called saved)
open AsyncAtomicExpiry (expired)

inductive Completion where
  | threw (assertion : Nat)
  | returned
  deriving Repr, DecidableEq

def completion : Branch → Completion
  | .tooShort => .threw 0
  | .wrongStatus => .threw 1
  | .passed => .returned

def checks : Branch → Nat
  | .tooShort => 1
  | .wrongStatus => 2
  | .passed => 3

/-- One failed check is terminal. The final notification is executed
    only after both status messages pass their own check. -/
inductive Parent (r : Sample) (a : Answer) (s : Store) :
    List Text → List Text → Nat → Completion → Prop where
  | short : r.lapse = some false →
      Harness.accepts none (.flag false) .undef = false →
      Parent r a s [r.report] [a.string] 1 (.threw 0)
  | status : r.lapse = some true →
      Harness.accepts none (.flag true) .undef = true →
      Harness.same (.text a.string) (.text expired) = false →
      Parent r a s (reports r a) [] 2 (.threw 1)
  | done : r.lapse = some true →
      Harness.accepts none (.flag true) .undef = true →
      Harness.same (.text a.string) (.text expired) = true →
      AtomicNotify.notify 0 0 .unlimited s = (0,t) →
      Harness.same (.number .posZero) (.number .posZero) = true →
      t.extra = s.extra → t.events = s.events →
      (∀ k, t.waiting k = s.waiting k) →
      Parent r a s (reports r a) [] 3 .returned

theorem parent (timing : Measured c r) (a : Answer) (s : Store) (free : s.waiting 0 = []) :
    let e := branch r a
    Parent r a s (called r a e) (saved a e) (checks e) (completion e) := by
  have sample := timing.compare
  dsimp only [branch]
  cases clock : (NumberText.canonical r.duration).ge limit <;> rw [clock] at sample
  · exact .short sample rfl
  · cases a with
    | mismatch => exact .status sample rfl rfl
    | timed =>
      obtain ⟨n,bytes,log,other⟩ := AtomicNotify.vacant 0 0 .unlimited s free
      have used : AtomicNotify.notify 0 0 .unlimited s = (0,(AtomicNotify.notify 0 0 .unlimited s).2) :=
        Prod.ext n rfl
      exact .done sample rfl rfl used rfl bytes log other

theorem Parent.exact (ok : Parent r a s consumed unread count out) :
    consumed ++ unread = reports r a ∧
    (out = .returned ↔ r.lapse = some true ∧ a = .timed) ∧
    (out = .threw 0 ↔ r.lapse = some false) ∧
    (out = .threw 1 ↔ r.lapse = some true ∧ a = .mismatch) := by
  cases ok with
  | short sample => rw [sample]; exact ⟨rfl,by simp,by simp,by simp⟩
  | status sample _ bad =>
    cases a with
    | timed => cases bad
    | mismatch => rw [sample]; exact ⟨rfl,by decide,by decide,by decide⟩
  | done sample _ good _ _ _ _ _ =>
    cases a with
    | mismatch => cases good
    | timed => rw [sample]; exact ⟨rfl,by decide,by decide,by decide⟩

theorem Parent.unique (ok : Parent r a s consumed unread count out)
    (other : Parent r a s used pending total answer) :
    out = answer ∧ count = total ∧ consumed = used ∧ unread = pending := by
  cases ok <;> cases other <;> first
    | exact ⟨rfl,rfl,rfl,rfl⟩
    | have equal := (show r.lapse = some true by assumption).symm.trans
        (show r.lapse = some false by assumption)
      cases equal
    | have equal := (show Harness.same (.text a.string) (.text expired) = true by assumption).symm.trans
        (show Harness.same (.text a.string) (.text expired) = false by assumption)
      cases equal

end JsProof.Test262.AtomicSleep
