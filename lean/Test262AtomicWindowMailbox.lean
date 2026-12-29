import Test262AtomicWindowWait

/-!
The child produces FIFO messages directly, with no source-level broadcast, poll counter or setup transfer. A missing end marker, duplicate marker, failed comparison, or skipped report cannot satisfy the terminal state.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AtomicWindow
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number Datum)
open AtomicAccess (Read)
open Objects.DataViews (Format Span Bytes zeros residue)
open AtomicCell (Scalar Record Serial)
open AtomicImmediate (inspected)
open AtomicViews (Generator span layout indexOf)
open AtomicSuspend (finish2023 mismatch timed)
open AtomicImmediate (choose omitted)
open AtomicViews (History fill)
open AtomicNotify (Waiter)

open AtomicAgent (Steps Finished Accounted Mail)

structure Worker where
  arrows : List Generator
  a : Text
  b : Text
  c : Text
  last : Text
  deriving Repr, Lean.ToExpr

structure Program where
  worker : Worker
  first : Text
  next : Text
  checkEach : Text
  stop : Text
  deriving Repr, Lean.ToExpr

def Worker.remaining (w : Worker) : List Text :=
  (w.arrows.map (fun _ => w.c ++ mismatch)) ++ [w.last]

def Worker.reports (w : Worker) : List Text :=
  (w.a ++ timed)::(w.b ++ mismatch)::w.remaining

def startMail (reports : List Text) : Mail :=
  { active := true, observed := true, future := reports }

theorem accounted (reports : List Text) : Accounted reports (startMail reports) :=
  ⟨rfl,fun _ => rfl,fun bad => by cases bad⟩

theorem delivered (e : Steps (startMail reports) schedule last) (done : Finished last) :
    last.received = reports := by
  have kept := e.preserves (accounted _)
  have ok := kept.split
  rw [done.drained,(kept.closed done.exited).2,List.nil_append,List.append_nil] at ok
  exact ok

/-- Possibility of draining all pending reports, independent of timing. No fairness claim. -/
theorem continuable (e : Steps (startMail reports) schedule s) :
    ∃ more last, Steps s more last ∧ Finished last ∧ last.received = reports := by
  have seen : s.observed = true := by
    suffices ∀ {m}, Steps m schedule s → m.observed = true → s.observed = true from this e rfl
    clear e
    intro m steps
    induction steps with
    | done => exact id
    | cons one _ ih =>
      intro prior
      apply ih
      cases one <;> first | exact prior | rfl
  obtain ⟨tail,last,steps,done⟩ := AtomicAgent.remaining s seen (e.preserves (accounted _))
  exact ⟨_,_,steps,done,delivered (e.append steps) done⟩

def same (x y : Text) := Harness.same (.text x) (.text y)

/-- Each condition consumes a fresh report, assigns it to r and compares r to stop.
Only a final sentinel can terminate the loop with the mailbox drained. -/
def drain (p : Program) : List Text → Option Nat
  | [] => none
  | x::xs =>
    if x = p.stop then
      if xs = [] then some 0 else none
    else if same x p.checkEach then
      (drain p xs).map Nat.succ
    else none

inductive Drained (p : Program) : List Text → Nat → Text → Prop where
  | endReport : Drained p [p.stop] 0 p.stop
  | more : x ≠ p.stop → same x p.checkEach = true →
      Drained p xs n last → Drained p (x::xs) (n+1) last

theorem drain_iff : drain p xs = some n ↔ Drained p xs n p.stop := by
  constructor
  · intro ok
    induction xs generalizing n with
    | nil => cases ok
    | cons x xs ih =>
      rw [drain] at ok
      split at ok
      next endReached =>
        split at ok
        next empty => subst x xs; cases ok; exact .endReport
        next => cases ok
      next more =>
        split at ok
        next passed =>
          cases step : drain p xs <;> rw [step] at ok
          · cases ok
          cases ok
          exact .more more passed (ih step)
        next => cases ok
  · suffices ∀ {last}, Drained p xs n last → drain p xs = some n from this
    intro last got
    induction got with
    | endReport => rw [drain,ite_eq_left rfl,ite_eq_left rfl]
    | more neq pass _ ih => rw [drain,ite_eq_right neq,ite_eq_left pass,ih]; rfl

theorem Drained.size (ok : Drained p xs n last) : xs.length = n + 1 ∧ last = p.stop := by
  induction ok with
  | endReport => exact ⟨rfl,rfl⟩
  | more _ _ _ ih => exact ⟨congrArg Nat.succ ih.1,ih.2⟩

inductive Checked (p : Program) : List Text → Nat → Prop where
  | done : same x p.first = true → same y p.next = true → Drained p xs n p.stop →
    Checked p (x::y::xs) (n+2)

def consume (p : Program) (reports : List Text) : Option Nat := do
  let x::y::xs := reports | none
  guard (same x p.first)
  guard (same y p.next)
  let n ← drain p xs
  pure (n+2)

theorem consume_iff : consume p xs = some n ↔ Checked p xs n := by
  constructor
  · intro ok
    cases xs with
    | nil => cases ok
    | cons x ys =>
      cases ys with
      | nil => cases ok
      | cons y tail =>
        obtain ⟨_,a,ok⟩ := unpack ok
        obtain ⟨_,b,ok⟩ := unpack ok
        obtain ⟨_,last,ok⟩ := unpack ok
        cases ok
        exact .done (GeneratorMeta.guarded a) (GeneratorMeta.guarded b) (drain_iff.mp last)
  · intro ok
    cases ok with
    | done a b last =>
      rw [consume,guard,ite_eq_left a,guard,ite_eq_left b,drain_iff.mpr last]
      rfl

end JsProof.Test262.AtomicWindow
