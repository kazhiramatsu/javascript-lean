import Test262AtomicSignalGate

/-!
A missed first pulse short-circuits the consumer before the first getReport. A delayed worker can win the notification yet report too large a duration, leaving the status unread. Only renotify checks the status before the second pulse.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AtomicSignal
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number Datum)
open AtomicAccess (Read)
open Objects.DataViews (Format Span Bytes zeros residue)
open AtomicCell (Scalar Record Serial)
open AtomicAgent (View)
open AtomicImmediate (inspected)
open AtomicNotify (Effect Waiter Count)
open AtomicWaitGate (Layout)

open AtomicAgent (Merge Ordered Together Limit Notice)
open AsyncAtomicWake (Sample Clock Measured)
open AsyncAtomicWoken (under timely)
open AsyncAtomicNotify (notifiedText)

open AtomicNotify (State notify)

/-- Every observation is in main-agent order. The helper's readiness
assertion is discharged by the counter proof, before this suffix. -/
inductive Check where
  | notice (n : Nat) (matched : Bool)
  | get (report : Text)
  | elapsed (result : Bool)
  | status (matched : Bool)
  deriving DecidableEq, Repr

inductive Branch where
  | missed | delayed | done
  deriving DecidableEq, Repr

def ack (same : Bool) := [Check.get notifiedText,.status same]

def observations (style : Style) (r : Sample) : Branch → List Check
  | .missed => [.notice 0 false]
  | .delayed => [.notice 1 true,.get r.report,.elapsed false]
  | .done =>
    .notice 1 true ::
      match style with
      | .renotify => ack true ++ [.notice 0 true]
      | .absent => .notice 0 true :: ack true
      | .elapsed => [.get r.report,.elapsed true] ++ ack true

def classify (kind : Style) (pos : Position) (r : Sample) :=
  if pos = .afterNotify then Branch.missed
  else if kind.measures && !under r then .delayed else .done

def matchesStatus (expected : Text) :=
  Harness.same (.text notifiedText) (.text expected)

def repeatPulse (next : Option Notice) (t : State S) : Option Check := do
  let some n := next | none
  let amount := (notify 0 0 n.limit.count t).1
  pure (.notice amount (decide (amount = n.expected)))

def suffix (style : Style) (t : State S) (again : Option Notice)
    (status : Text) (r : Sample) : Option (List Check) :=
  match style with
  | .elapsed => do
      let ok ← timely r
      pure ([.get r.report,.elapsed ok] ++ if ok then ack (matchesStatus status) else [])
  | .renotify => do
      if matchesStatus status then pure (ack true ++ [← repeatPulse again t])
      else pure (ack false)
  | .absent => do
      let test ← repeatPulse again t
      pure (test :: match test with
        | .notice _ true => ack (matchesStatus status)
        | _ => [])

def trace (p : Program) (pos : Position) (s : State S) (r : Sample) : Option (List Check) :=
  let (n,t) := first pos 1 0 p.initial.limit s
  if n = p.initial.expected then do
    let rest ← suffix p.style t p.again p.status r
    pure (.notice n true :: rest)
  else pure [.notice n false]

theorem repeat_ok (e : Pulse pos 1 0 c s n t) {a : Notice} (expected : a.expected = 0) :
    repeatPulse (some a) t = some (.notice 0 true) := by
  dsimp only [repeatPulse]
  rw [(e.once _).1,expected]
  rfl

theorem accepted (admitted : Checked p) (ok : Measured clock r)
    (e : Pulse pos 1 0 c s n t) :
    suffix p.style t p.again p.status r = some
      (match p.style with
      | .elapsed => [.get r.report,.elapsed (under r)] ++ if under r then ack true else []
      | .renotify => ack true ++ [.notice 0 true]
      | .absent => .notice 0 true :: ack true) := by
  have status : matchesStatus p.status = true :=
    (Harness.same_iff _ _).mpr (congrArg Datum.text admitted.status.symm)
  have again := admitted.again
  revert again
  cases p.style <;> cases p.again <;> intro again <;> try contradiction
  · rw [suffix,status]
    exact repack (repeat_ok e again) rfl
  · rw [suffix,status]
    exact repack (repeat_ok e again) rfl
  · rw [suffix,status]
    exact repack (AsyncAtomicWoken.compare ok) rfl

theorem classified (p : Program) (admitted : Checked p) (clock : Measured c r)
    (pos : Position) (s : State S) (clear : s.waiting 0 = []) :
    trace p pos s r = some (observations p.style r (classify p.style pos r)) := by
  have e := atCut pos 1 0 p.initial.limit s clear
  rw [trace,e.step,admitted.initial]
  have rest := accepted admitted clock e
  cases pos with
  | afterNotify => rfl
  | beforeLoad | beforeNotify =>
    refine repack rest ?_
    cases p.style <;> cases h : under r <;>
      simp only [classify,Style.measures,h,observations] <;> rfl

theorem success_iff (k : Style) (pos : Position) (r : Sample) :
    classify k pos r = .done ↔
      pos ≠ .afterNotify ∧ (k = .elapsed → under r = true) := by
  cases k <;> cases pos <;> cases h : under r <;> simp [classify,Style.measures,h]

theorem missed_iff (k : Style) (pos : Position) (r : Sample) :
    classify k pos r = .missed ↔ pos = .afterNotify := by
  cases pos <;> simp [classify] <;> split <;> simp

theorem delayed_iff (k : Style) (pos : Position) (r : Sample) :
    classify k pos r = .delayed ↔ pos ≠ .afterNotify ∧ k = .elapsed ∧ under r = false := by
  cases k <;> cases pos <;> cases h : under r <;> simp [classify,Style.measures,h]

end JsProof.Test262.AtomicSignal
