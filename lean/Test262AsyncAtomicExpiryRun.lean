import Test262AsyncAtomicExpiryWorker

/-!
The executable comparison of report values is equivalent to completion for the parsed worker on every initially empty wait list at the selected key.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncAtomicExpiry
open Objects.DataViews (Format Span Bytes zeros residue)
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number Datum)
open AtomicAccess (Read)
open AtomicWaitGate (Layout)
open AtomicCell (Scalar Record Serial)
open AtomicImmediate (area fmt inspected)
open AtomicAgent (View Mail Event Steps Finished initial Ordered Merge Together counterLog sent)
open Async (Outcome)
open AsyncAtomicAgent (Work Ledger Job queue message unit value)
open AsyncAtomicNotify (Prototypes Exposed Present WaitState add sleeper)

structure Program where
  view : View
  args : List Arg
  checks : List Text
  post : AtomicAgent.Notice
  deriving Repr, Lean.ToExpr

def run (_strict : Bool) (p : Program) : Option (List Text) := do
  guard (AtomicImmediate.admitted p.view.layout)
  guard (decide (outputs p.args = p.checks ∧ p.checks ≠ []))
  guard (AtomicAgent.validNotice (some p.post))
  pure (outputs p.args)

def Worker (args : List Arg) (xs : List Text) :=
  ∀ (S : Type) (caller key : Nat) (w : WaitState S), w.waiting key = [] →
    ∃ t endState, FinishedWorker caller key w args xs t endState

theorem worker_iff : Worker args xs ↔ xs = outputs args := by
  constructor
  · intro ok
    obtain ⟨_,_,done⟩ := ok Unit 0 0 ⟨(),fun _ => [],[]⟩ rfl
    exact done.path.result.1
  · rintro rfl _ caller _ _ free
    exact finishes free caller args

structure Runs (_strict : Bool) (p : Program) (out : List Text) : Prop where
  shared : AtomicImmediate.admitted p.view.layout = true
  worker : Worker p.args out
  same : out = p.checks
  used : p.checks ≠ []
  notify : AtomicAgent.CorrectNotice (some p.post)

theorem run_iff : run strict p = some out ↔ Runs strict p out := by
  constructor
  · intro ok
    obtain ⟨_,valid,ok⟩ := unpack ok
    obtain ⟨_,same,ok⟩ := unpack ok
    obtain ⟨_,notice,ok⟩ := unpack ok
    cases ok
    obtain ⟨same,used⟩ := of_decide_eq_true (GeneratorMeta.guarded same)
    exact ⟨GeneratorMeta.guarded valid,worker_iff.mpr rfl,same,used,
      AtomicAgent.notice_iff.mp (GeneratorMeta.guarded notice)⟩
  · intro ok
    have eq := worker_iff.mp ok.worker
    rw [run,ok.shared,AtomicAgent.notice_iff.mpr ok.notify,← eq,decide_eq_true
      (show out = p.checks ∧ p.checks ≠ [] from ⟨ok.same,ok.used⟩)]
    rfl

def accesses (v : View) (args : List Arg) := args.map (fun _ => inspected v.layout 0)

theorem memory (v : View) (args : List Arg) (little : Bool) :
    Serial v.format (v.data little) (accesses v args) zeros zeros ∧ Ordered (accesses v args) := by
  induction args with
  | nil => exact ⟨.nil,fun _ mem => by cases mem⟩
  | cons _ _ ih =>
    have seen : (v.data little).read zeros = 0 :=
      Objects.DataViews.pack_zero (fun _ => rfl) _ _ _
    refine ⟨.cons seen ⟨.read,rfl⟩ ih.1,?_⟩
    intro r mem
    cases mem with
    | head => rfl
    | tail _ more => exact ih.2 r more

theorem merged (p : Program) (little : Bool)
    (walk : Steps (initial out) trace last) (done : Finished last)
    (weave : Merge (accesses p.view p.args)
      (counterLog p.view (AsyncAtomicAgent.extra trace)) order) :
    ∃ t, Together p.view.format (p.view.data little) (p.view.counter little) order zeros t ∧
      (p.view.data little).read t = 0 ∧ (p.view.counter little).read t = 1 := by
  let v := p.view
  obtain ⟨_,right,one,_⟩ := AtomicAgent.finished_counter walk done v little
  obtain ⟨left,sc⟩ := memory v p.args little
  rw [AsyncAtomicAgent.extra_read walk rfl done v] at weave
  have a : (v.data little).width = v.format.width := by cases v <;> rfl
  have b : (v.counter little).width = v.format.width := by cases v <;> rfl
  obtain ⟨t,realized,endData,endFlag⟩ := weave.interleave (AtomicAgent.separate v little).1
    (AtomicAgent.separate v little).2 left (AsyncAtomicAgent.extended v little right one) sc
    (AsyncAtomicAgent.ordered (AtomicAgent.counter_sc v trace) v) rfl rfl a b
  exact ⟨t,realized,endData.trans (Objects.DataViews.pack_zero (fun _ => rfl) _ _ _),
    endFlag.trans one⟩

theorem Runs.representative (ok : Runs strict p out)
    (walk : Steps (initial out) trace last) (done : Finished last) :
    Merge (accesses p.view p.args) (counterLog p.view (AsyncAtomicAgent.extra trace))
      (AtomicAgent.timeline p.view (accesses p.view p.args) (AsyncAtomicAgent.extra trace)) := by
  apply AtomicAgent.timeline_merged
  rw [AsyncAtomicAgent.extra_reports,AtomicAgent.published walk done,worker_iff.mp ok.worker,
    accesses,outputs,List.length_map,List.length_map]
  exact Nat.le_refl _

end JsProof.Test262.AsyncAtomicExpiry
