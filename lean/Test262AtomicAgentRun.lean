import Test262AtomicAgentTimeline

/-!
The safeBroadcast capability check requires a host that can block. WaitUntil observes one entry. The report checks, including the final optional notify call on a fresh empty list, are independent of tryYield.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AtomicAgent
open Objects.DataViews (Format Span Bytes zeros residue)
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number Datum)
open AtomicAccess (Read)
open AtomicWaitGate (Layout)
open AtomicCell (Scalar Record Serial)
open AtomicImmediate (area fmt inspected)

inductive Limit where
  | omitted | one
  deriving Lean.ToExpr, Repr, DecidableEq

def Limit.count : Limit → AtomicNotify.Count
  | .omitted => .unlimited
  | .one => AtomicNotify.normalize (.ofNat 1)

theorem one : Limit.one.count = .finite 1 := AtomicNotify.positive (n:=1) (by decide)

structure Notice where
  limit : Limit
  expected : Nat
  deriving Repr, Lean.ToExpr

def validNotice : Option Notice → Bool
  | none => true
  | some n => decide (n.expected = 0)

def CorrectNotice (post : Option Notice) : Prop :=
  ∀ n, post = some n → n.expected = 0

theorem notice_iff : validNotice post = true ↔ CorrectNotice post := by
  cases post with
  | none => exact ⟨fun _ _ e => (by cases e),fun _ => rfl⟩
  | some n =>
    exact ⟨fun ok m eq => (Option.some.inj eq) ▸ of_decide_eq_true ok,
      fun h => decide_eq_true (h n rfl)⟩

theorem CorrectNotice.unchanged (valid : CorrectNotice post) (seen : post = some n)
    (s : AtomicNotify.State S) (key caller : Nat) (empty : s.waiting key = []) :
    let (count,t) := AtomicNotify.notify caller key n.limit.count s
    count = n.expected ∧ t.extra = s.extra ∧ t.events = s.events ∧
      ∀ k, t.waiting k = s.waiting k := by
  rw [valid n seen]
  exact AtomicNotify.vacant caller key n.limit.count s empty

structure Program where
  view : View
  code : Body
  yieldHint : Bool
  checks : List Text
  post : Option Notice
  deriving Lean.ToExpr, Repr

def run (_strict : Bool) (p : Program) : Option Summary := do
  let out ← worker false p.view p.code
  guard (decide (out.messages = p.checks))
  guard (validNotice p.post)
  pure out

structure Runs (_strict : Bool) (p : Program) (out : Summary) : Prop where
  executed : Executed false p.view p.code out
  same : out.messages = p.checks
  notice : CorrectNotice p.post

theorem run_iff : run strict p = some out ↔ Runs strict p out := by
  constructor
  · intro ok
    obtain ⟨_,code,ok⟩ := unpack ok
    obtain ⟨_,same,ok⟩ := unpack ok
    obtain ⟨_,notice,ok⟩ := unpack ok
    cases ok
    exact ⟨worker_iff.mp code,of_decide_eq_true (GeneratorMeta.guarded same),
      notice_iff.mp (GeneratorMeta.guarded notice)⟩
  · intro ok
    rw [run,worker_iff.mpr ok.executed]
    dsimp only [Bind.bind,Option.bind]
    rw [ok.same,notice_iff.mpr ok.notice,decide_eq_true (Eq.refl p.checks)]
    rfl

theorem Runs.observed (ok : Runs strict p out)
    (walk : Steps (initial out.messages) trace last) (done : Finished last) (little : Bool) :
    last.received = p.checks ∧ sent trace = p.checks ∧
    ∃ t, Together p.view.format (p.view.data little) (p.view.counter little)
        (timeline p.view out.accesses trace) zeros t ∧
      (p.view.counter little).read t = 1 ∧
      (p.view.data little).read t =
        (p.view.data little).read (AtomicCell.commit (p.view.data little) out.accesses zeros) := by
  obtain ⟨t,joined,data,bitOne,messages⟩ :=
    ok.executed.shared little walk done (ok.executed.timeline walk done)
  exact ⟨messages.trans ok.same,(published walk done).trans ok.same,t,joined,bitOne,data⟩

end JsProof.Test262.AtomicAgent
