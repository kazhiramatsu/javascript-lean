import Test262AtomicSuspendMemory

/-!
The shared semantic certificate binds every argument, expected status, zero read and queue restoration. For a worker it also proves preservation through arbitrary complete FIFO deliveries and the final empty notification.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AtomicSuspend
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

open AtomicAgent (Merge Ordered Together Notice Steps initial Finished)
open AtomicImmediate (Delay clamp Receiver)

structure Body where
  bindings : Bindings
  waits : List Arg
  deriving Repr, Lean.ToExpr

structure Program where
  view : View
  body : Body
  claims : List Text
  post : Option Notice
  deriving Repr, Lean.ToExpr

def runner (worker : Bool) := if worker then 1 else 0

def checkPlan (worker : Bool) (p : Program) (ys : List Evaluated) :=
  decide (p.view ≠ View.short ∧ ys ≠ [] ∧ p.post.isSome = worker ∧ messages ys = p.claims) &&
    AtomicAgent.validNotice p.post

def run (worker _strict : Bool) (p : Program) : Option (List Evaluated) := do
  let ys ← evaluate p.body.bindings p.body.waits
  guard (checkPlan worker p ys)
  pure ys

structure Runs (worker _strict : Bool) (p : Program) (ys : List Evaluated) : Prop where
  sized : p.view ≠ View.short
  nonempty : ys ≠ []
  mode : p.post.isSome = worker
  same : messages ys = p.claims
  notice : AtomicAgent.CorrectNotice p.post
  conversion : Evaluates p.body.bindings p.body.waits ys
  addresses : Addressed p.view
  responses : Waits (runner worker) [] ys p.claims []
  readsZero : ∀ little, Serial p.view.format (p.view.data little) (reads p.view ys) zeros zeros

theorem run_iff : run worker strict p = some ys ↔ Runs worker strict p ys := by
  constructor
  · intro ok
    obtain ⟨zs,steps,more⟩ := unpack ok
    obtain ⟨_,tests,ok⟩ := unpack more
    cases ok
    have result := GeneratorMeta.guarded tests
    rw [checkPlan,Bool.and_eq_true] at result
    obtain ⟨valid,last⟩ := result
    obtain ⟨size,positive,mode,same⟩ := of_decide_eq_true valid
    refine ⟨size,positive,mode,same,AtomicAgent.notice_iff.mp last,evaluate_iff.mp steps,
      accessible _,?_,fun little => (serial _ little _).1⟩
    rw [← same]
    exact waited (q := []) ys (fun h => by cases h)
  · intro ran
    have plan : checkPlan worker p ys = true := by
      rw [checkPlan,Bool.and_eq_true,decide_eq_true_eq]
      exact ⟨⟨ran.sized,ran.nonempty,ran.mode,ran.same⟩,AtomicAgent.notice_iff.mpr ran.notice⟩
    have confirmed : guard (checkPlan worker p ys = true) = some () := by
      rw [guard,ite_eq_left plan]
      rfl
    exact repack (evaluate_iff.mpr ran.conversion) (repack confirmed rfl)

theorem Runs.boundary (ran : Runs w strict p ys) :
    ∃ arg suffix y rest,
      p.body.waits = arg::suffix ∧ ys = y::rest ∧
      Coerced p.body.bindings arg y.atom y.calls ∧
      p.claims = timed::messages rest ∧
      finish2023 (runner w) [] 0 0 y.atom.delay = some (timed,[]) ∧
      syncTail2025 (admit (runner w) []) = (notified,[.blocking (runner w)]) ∧
      Harness.same (.text timed) (.text notified) ≠ true := by
  obtain ⟨y,more,_,rfl,_,old,new,_⟩ :=
    ran.responses.first ran.nonempty (fun h => by cases h)
  have ne : Harness.same (.text timed) (.text notified) ≠ true := by decide
  have pairs := ran.conversion
  generalize eq : p.body.waits = xs at pairs
  cases pairs with
  | cons step _ => exact ⟨_,_,_,_,rfl,rfl,step,ran.same.symm,old,new,ne⟩

theorem Runs.transfer (ran : Runs true strict p ys)
    (trace : Steps (initial (messages ys)) xs last) (done : Finished last) (little : Bool) :
    AtomicAgent.sent xs = p.claims ∧ last.received = p.claims ∧
    Joint p.view little (afterMark p.view ys xs) := by
  obtain ⟨sent,got,mem⟩ := delivered p.view ys little trace done
  exact ⟨sent.trans ran.same,got.trans ran.same,mem⟩

theorem Runs.cleanup (ran : Runs true strict p ys)
    (s : AtomicNotify.State S) (empty : s.waiting 0 = []) :
    ∃ n, p.post = some n ∧ n.expected = 0 ∧
      (AtomicNotify.notify 0 0 n.limit.count s).1 = 0 ∧
      (AtomicNotify.notify 0 0 n.limit.count s).2.events = s.events ∧
      ∀ j, (AtomicNotify.notify 0 0 n.limit.count s).2.waiting j = s.waiting j := by
  have active := ran.mode
  cases eq : p.post with
  | none => rw [eq] at active; cases active
  | some n => exact ⟨n,rfl,ran.notice n eq,(ran.responses.zero s empty n.limit.count).2⟩

end JsProof.Test262.AtomicSuspend
