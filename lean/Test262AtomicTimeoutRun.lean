import Test262AtomicTimeoutReports

/-!
Conditional run relation under the ES2023 synchronous timeout branch and complete eventual delivery. No inference from elapsed sleep to a registration count.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AtomicTimeout
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number Datum)
open AtomicAccess (Read)
open Objects.DataViews (Bytes zeros)
open AtomicAgent (View)
open AtomicNotify (Effect Waiter Count State)
open AtomicSuspend (admit resume2023 syncTail2025 notified timed)
open AtomicBatch (held called)

open AtomicBatch (Observation)
open AtomicRetry (Ready Weave Joint Clear fresh)

structure Program where
  kind : Kind
  claim : Nat
  reports : List Text
  deriving Repr, DecidableEq, Lean.ToExpr

/-- The parent assertion runs before sleep and all getReport calls.
    An incorrect count aborts the script even if all agents later finish. -/
inductive Observed (p : Program) (n : Nat) (mail : List Text) : Observation → Prop where
  | stop : n ≠ p.claim → Observed p n mail ⟨.wrongCount n p.claim,1,[],mail⟩
  | success : n = p.claim → Seen p.kind mail p.reports →
      Observed p n mail ⟨.returned,1+p.reports.length,mail,[]⟩

def outcome (k : Kind) (m : Schedule) (mail : List Text) : Observation :=
  if k.amount ≤ m.active.length then ⟨.returned,1+k.ids.length,mail,[]⟩
  else ⟨.wrongCount (hits k.count m.active) k.amount,1,[],mail⟩

variable {p : Program} {inbox : List Emission}

theorem classify (right : p.claim = p.kind.amount) (text : p.reports = expected p.kind)
    (ok : Admitted p.kind.ids p.kind.count m) (delivery : inbox.Perm (emitted p.kind m)) :
    Observed p (hits p.kind.count m.active) (inbox.map Prod.snd) obs ↔
      obs = outcome p.kind m (inbox.map Prod.snd) := by
  by_cases success : p.kind.amount ≤ m.active.length
  · have hit := (enough p.kind m).mpr success
    have agree := hit.trans right.symm
    have mail := (accounted ok delivery).2.2
    rw [hit] at mail
    rw [outcome,ite_eq_left success]
    constructor
    · intro game
      cases game with
      | stop failed => exact False.elim (failed agree)
      | success => rw [text,size]
    · rintro rfl
      have seen := (seen_iff (k := p.kind) (reports := p.reports) mail).mpr text
      have actual := Observed.success agree seen
      rw [text,size] at actual
      exact actual
  · have miss : hits p.kind.count m.active ≠ p.claim :=
      fun hit => success ((enough _ _).mp (hit.trans right))
    rw [outcome,ite_eq_right success]
    constructor
    · intro game
      cases game with
      | stop => rw [right]
      | success hit => exact False.elim (miss hit)
    · rintro rfl
      have actual := Observed.stop (p := p) (mail := inbox.map Prod.snd) miss
      rw [right] at actual
      exact actual

structure Witness (p : Program) (m : Schedule) (inbox : List Emission)
    (obs : Observation) : Prop where
  schedule : Admitted p.kind.ids p.kind.count m
  deliveries : inbox.Perm (emitted p.kind m)
  seen : Observed p (hits p.kind.count m.active) (inbox.map Prod.snd) obs
  memory : ∀ little, ∃ rs actions t,
    Ready p.kind.layout.view p.kind.ids.length 0 rs ∧
    Weave (m.early ++ m.late) rs actions ∧ Joint (p.kind.layout.span little) actions zeros t ∧
    Clear (p.kind.layout.span little) t ∧ (p.kind.layout.span little).count.read t = p.kind.ids.length
  ordered : ∃ u v t, Ordered 0 p.kind.count m fresh u v t

structure Runs (_strict : Bool) (p : Program) (n : Nat) : Prop where
  right : p.claim = p.kind.amount
  text : p.reports = expected p.kind
  capability : AtomicRetry.Capability p.kind.layout.view.layout.big
  calls : n = 1 + p.kind.ids.length
  characterize : ∀ m (box : List Emission), Admitted p.kind.ids p.kind.count m →
    box.Perm (emitted p.kind m) → ∀ obs,
      Observed p (hits p.kind.count m.active) (box.map Prod.snd) obs ↔
        obs = outcome p.kind m (box.map Prod.snd)

theorem Runs.witness (ok : Runs strict p n) (plan : Admitted p.kind.ids p.kind.count m)
    (delivery : inbox.Perm (emitted p.kind m)) :
    Witness p m inbox (outcome p.kind m (inbox.map Prod.snd)) :=
  ⟨plan,delivery,(ok.characterize m _ plan delivery _).mpr rfl,
    fun little => possible plan little,plan.realized rfl⟩

def run (_strict : Bool) (p : Program) : Option Nat := do
  guard (decide (p.claim = p.kind.amount))
  guard (decide (p.reports = expected p.kind))
  pure (1+p.kind.ids.length)

theorem run_iff : run strict p = some n ↔ Runs strict p n := by
  unfold run
  constructor
  · intro ok
    obtain ⟨_,amount,ok⟩ := unpack ok
    obtain ⟨_,reports,ok⟩ := unpack ok
    have a := of_decide_eq_true (GeneratorMeta.guarded amount)
    have b := of_decide_eq_true (GeneratorMeta.guarded reports)
    cases ok
    exact ⟨a,b,AtomicAgent.capability _,rfl,fun _ _ plan delivery _ => classify a b plan delivery⟩
  · intro ok
    rw [ok.calls,ok.right,ok.text]
    cases p.kind <;> rfl

end JsProof.Test262.AtomicTimeout
