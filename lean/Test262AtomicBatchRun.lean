import Test262AtomicBatchReports

/-!
Classify the assertion at the actual removal count. A successful comparison proceeds to collect all messages, while a failed one stops immediately, leaving every emitted message unread.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AtomicBatch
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

open AtomicRetry (Notice Arg)

open AtomicRetry (fresh)

structure Program where
  kind : Kind
  claim : Nat
  reports : List Text
  deriving Lean.ToExpr, Repr, DecidableEq

inductive Verdict where
  | returned
  | wrongCount (actual expected : Nat)
  | wrongText
  deriving Repr, DecidableEq

structure Observation where
  verdict : Verdict
  checked : Nat
  consumed : List Text
  unread : List Text
  deriving Repr, DecidableEq

def arrived (p : Program) (n : Nat) (mail values : List Text) : Observation :=
  if n = p.claim then
    let verdict := if values = p.reports then Verdict.returned else .wrongText
    ⟨verdict,1 + values.length,mail,[]⟩
  else ⟨.wrongCount n p.claim,1,[],mail⟩

def outcome (k : Kind) (early late order : List Nat) : Observation :=
  let mail := order.map (message k)
  if late.isEmpty then
    ⟨.returned,1+k.agents.length,mail,[]⟩
  else ⟨.wrongCount early.length k.agents.length,1,[],mail⟩

/-- At a non-matching count, the handler has no read to perform. It never
attempts to inspect the absent reports. Here mail contains just the writes of
the woken agents, possibly published after the parent has thrown. -/
inductive Observed (p : Program) (n : Nat) (ids : List Nat) : Observation → Prop where
  | failed : n ≠ p.claim →
      Observed p n ids (arrived p n (ids.map (message p.kind)) [])
  | success : n = p.claim → Seen p.kind ids values →
      Observed p n ids (arrived p n (ids.map (message p.kind)) values)

variable {p : Program} {k : Kind}

theorem classify {ids : List Nat} (right : p.claim = p.kind.agents.length)
    (valid : p.reports = expected p.kind) (cut : Schedule p.kind early late)
    (posted : ids.Perm early) :
    Observed p (ring p.kind early fresh).1 ids obs ↔ obs = outcome p.kind early late ids := by
  have count := (selected cut (s := fresh) rfl).1
  change (ring p.kind early fresh).1 = early.length at count
  rw [count]
  cases late with
  | nil =>
    have full := cut.full_iff.mpr rfl
    have hit := full.trans right.symm
    have earlyAll : early.Perm p.kind.agents := by
      unfold Schedule at cut
      rw [List.append_nil] at cut
      exact cut
    have all := posted.trans earlyAll
    have chosen : arrived p early.length (ids.map (message p.kind)) (expected p.kind) =
        outcome p.kind early [] ids := by
      rw [arrived,ite_eq_left hit,ite_eq_left valid.symm,expected,List.length_map]
      rfl
    constructor
    · intro ok
      cases ok with
      | failed bad => exact (bad hit).elim
      | success _ marked =>
        rw [(seen_iff all).mp marked]
        exact chosen
    · rintro rfl
      rw [← chosen]
      exact .success hit (seen _ all)
  | cons i rest =>
    have miss : early.length ≠ p.claim :=
      fun h => by cases cut.full_iff.mp (h.trans right)
    have chosen : arrived p early.length (ids.map (message p.kind)) [] =
        outcome p.kind early (i::rest) ids := by
      rw [arrived,ite_eq_right miss,right]
      rfl
    constructor
    · intro ok
      cases ok with
      | failed => exact chosen
      | success bad => exact (miss bad).elim
    · rintro rfl
      rw [← chosen]
      exact .failed miss

def run (_strict : Bool) (p : Program) : Option Nat := do
  guard (decide (p.claim = p.kind.agents.length))
  guard (decide (p.reports = expected p.kind))
  pure (1+p.kind.agents.length)

structure Runs (_strict : Bool) (p : Program) (n : Nat) : Prop where
  amount : p.claim = p.kind.agents.length
  identical : p.reports = expected p.kind
  capability : AtomicRetry.Capability p.kind.view.layout.big
  reactions : ∀ early late (ids : List Nat), Schedule p.kind early late → ids.Perm early → ∀ obs,
    Observed p (ring p.kind early fresh).1 ids obs ↔ obs = outcome p.kind early late ids
  checks : n = 1+p.kind.agents.length

theorem run_iff : run strict p = some n ↔ Runs strict p n := by
  constructor
  · intro ok
    obtain ⟨_,amount,ok⟩ := unpack ok
    obtain ⟨_,reports,ok⟩ := unpack ok
    cases ok
    have one := of_decide_eq_true (GeneratorMeta.guarded amount)
    have two := of_decide_eq_true (GeneratorMeta.guarded reports)
    exact ⟨one,two,AtomicAgent.capability _,fun _ _ _ a b _ => classify one two a b,rfl⟩
  · intro ok
    rw [run,ok.amount,ok.identical,ok.checks]
    cases p.kind with
    | labels x | nan x => cases x <;> rfl
    | common | mixed => rfl

end JsProof.Test262.AtomicBatch
