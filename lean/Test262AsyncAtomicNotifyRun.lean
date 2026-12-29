import Test262AsyncAtomicNotifyObjects

/-!
Every queued query must satisfy the infinite wait branch. The script returns the number of removed waiters synchronously. Completion requires exactly one later successful $DONE and an empty rejection tracker.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncAtomicNotify
open Objects.DataViews (Format Span Bytes zeros residue)
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number Datum)
open AtomicAccess (Read)
open AtomicWaitGate (Layout)
open AtomicCell (Scalar Record Serial)
open AtomicImmediate (Query Response Probe Environment Responds respond respond_iff admitted
  gate area fmt inspected Good good_iff)

open AtomicNotify (Effect Waiter)
open AsyncAtomicImmediate (Work Ledger Job reserved arrayResult unitResult failedResult entry
  sequence Pending listen Ready During Collected collect shift Assertion Verified asserted
  asserted_iff ResultLog signal Delivered)

inductive Route where
  | single | all
  deriving Lean.ToExpr, Repr, DecidableEq

def Route.start : Route → Nat
  | .single => 0
  | .all => 3

def Route.Allows (m : Route) (n : Nat) : Prop :=
  match m with
  | .single => n = 1
  | .all => n ≠ 0 ∧ n ≤ 4294967295

def Route.allows : Route → Nat → Bool
  | .single,n => decide (n = 1)
  | .all,n => decide (n ≠ 0 ∧ n ≤ 4294967295)

theorem allowed_iff {m : Route} : m.allows n = true ↔ m.Allows n := by
  cases m <;> simp only [Route.allows,Route.Allows,decide_eq_true_eq]

def Route.Finished (m : Route) (n : Nat) (checks : List Assertion) (out : ResultLog) :=
  match m with
  | .single => Single checks out
  | .all => Many n checks out

theorem Route.total {m : Route} (ok : m.Allows n) (checks : List Assertion) :
    ∃ out, m.Finished n checks out := by
  cases m with
  | single => exact single_total checks
  | all =>
    cases n with
    | zero => exact False.elim (ok.1 rfl)
    | succ n => exact many_total n checks

theorem Route.once {m : Route} (valid : m.Allows n) (ok : m.Finished n checks out) :
    (out.reports = [unitResult] ↔ Verified (answers n) checks) ∧
    out.ledger.queue = [] ∧ out.ledger.unhandled = [] := by
  cases m with
  | single =>
    change n = 1 at valid
    subst n
    exact ⟨Single.once_iff ok,Single.empty ok,Single.clean ok⟩
  | all =>
    change Many n checks out at ok
    exact ⟨ok.done.once_iff,ok.done.empty,ok.done.clean⟩

structure Program where
  env : Environment
  route : Route
  qs : List Query
  claims : List Assertion
  deriving Lean.ToExpr, Repr

def Program.enabled (p : Program) :=
  p.route.allows p.qs.length && (!p.claims.isEmpty) && p.qs.all (accepted p.env)

def run (_strict : Bool) (p : Program) : Option Nat :=
  if p.enabled && p.claims.all (Assertion.check (answers p.qs.length)) then some p.qs.length
  else none

structure Runs (_strict : Bool) (p : Program) (n : Nat) : Prop where
  num : n = p.qs.length
  route : p.route.Allows n
  asserted : p.claims.isEmpty = false
  queued : ∀ q ∈ p.qs, Waits p.env q
  passed : Verified (answers n) p.claims

theorem run_iff : run strict p = some n ↔ Runs strict p n := by
  rw [run]
  constructor
  · intro ok
    split at ok
    next good =>
      cases ok
      rw [Program.enabled,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at good
      obtain ⟨⟨⟨allow,test⟩,qs⟩,passed⟩ := good
      exact ⟨rfl,allowed_iff.mp allow,by cases h : p.claims.isEmpty <;> rw [h] at test <;> cases test <;> rfl,
        fun q mem => waits_iff.mp ((Values.checked_all _ _).mp qs q mem),
        AsyncAtomicImmediate.verified_iff.mp passed⟩
    next => cases ok
  · rintro ⟨rfl,valid,test,queued,passed⟩
    have good := (Values.checked_all (accepted p.env) p.qs).mpr fun q mem =>
      waits_iff.mpr (queued q mem)
    rw [Program.enabled,allowed_iff.mpr valid,test,good,AsyncAtomicImmediate.verified_iff.mpr passed]
    rfl

theorem Runs.effects (ok : Runs strict p n) (caller key : Nat) (s : WaitState S)
    (clear : s.waiting key = []) (proto : Prototypes) (h : Objects.Heap H) (little : Bool) :
    let start := p.route.start
    let (objects,k) := issue proto start h n
    let (count,t) := wake caller key start n s
    count = n ∧ Issued proto start n h objects k ∧
      Serial (fmt p.env.layout) (area p.env.layout little) (observations p.env p.qs) zeros zeros ∧
      Woken s t key start n ∧
      (∃ out, p.route.Finished n p.claims out ∧ out.reports = [unitResult] ∧
        out.ledger.queue = [] ∧ out.ledger.unhandled = []) := by
  obtain ⟨out,ran⟩ := Route.total ok.route p.claims
  obtain ⟨same,empty,clean⟩ := Route.once ok.route ran
  obtain ⟨count,cleared⟩ := notify_all caller key p.route.start n s clear
  exact ⟨count,issued _ _ _ _,(observed ok.queued little).1,cleared,out,ran,
    same.mpr ok.passed,empty,clean⟩

end JsProof.Test262.AsyncAtomicNotify
