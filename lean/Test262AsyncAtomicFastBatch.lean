import Test262AsyncAtomicFastDelay

/-!
Read-only timed-out reports and their conversion traces. The same shared block carries both the live startup counter and the zero-valued data slot.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncAtomicFast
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
open AtomicImmediate (Context Timeout Dispatch Delay Answer Query Response Environment Responds)
open AsyncAtomicAgent (Work Ledger Job queue message unit value)

structure Sent where
  suspended : Bool
  reply : Response

def Sent.text (s : Sent) : Text := s.reply.answer.string

def messages (xs : List Sent) := xs.map Sent.text

def accesses (v : View) (xs : List Sent) := xs.map (fun _ => inspected v.layout 0)

def batch (v : View) (ctx : Context) : List Report → Option (List Sent)
  | [] => some []
  | q::qs => do
    let r ← runOne v ctx q
    let tail ← batch v ctx qs
    pure (⟨q.suspended,r⟩::tail)

inductive Batch (v : View) (ctx : Context) : List Report → List Sent → Prop where
  | empty : Batch v ctx [] []
  | cons : Accepted v ctx q r → Batch v ctx qs rs →
      Batch v ctx (q::qs) (⟨q.suspended,r⟩::rs)

theorem batch_iff : batch v ctx qs = some rs ↔ Batch v ctx qs rs := by
  constructor
  · intro ok
    induction qs generalizing rs with
    | nil => cases ok; exact .empty
    | cons q qs ih =>
      rw [batch] at ok
      obtain ⟨r,reply,ok⟩ := unpack ok
      obtain ⟨rest,next,ok⟩ := unpack ok
      cases ok
      exact .cons (runOne_iff.mp reply) (ih next)
  · intro ok
    induction ok with
    | empty => rfl
    | cons answer _ ih => exact repack (runOne_iff.mpr answer) (repack ih rfl)

theorem Batch.occurrence (ok : Batch v ctx qs rs) (sent : s ∈ rs) :
    ∃ q ∈ qs, q.suspended = s.suspended ∧ Accepted v ctx q s.reply := by
  induction ok with
  | empty => cases sent
  | cons reply _ ih =>
    cases sent with
    | head => exact ⟨_,.head _,rfl,reply⟩
    | tail _ mem =>
      obtain ⟨q,member,flag,calls⟩ := ih mem
      exact ⟨q,.tail _ member,flag,calls⟩

theorem Batch.truthy (ok : Batch v ctx qs rs) (sent : x ∈ messages rs) :
    x = ascii "timed-out" ∧ (Datum.text x).truth = true := by
  induction ok with
  | empty => cases sent
  | cons reply _ ih =>
    cases sent with
    | head =>
      dsimp only [Sent.text]
      rw [reply.exact.1]
      exact ⟨rfl,rfl⟩
    | tail _ mem => exact ih mem

theorem Batch.sequence (ok : Batch v ctx qs rs) :
    rs.map Sent.suspended = qs.map Report.suspended ∧ rs.length = qs.length := by
  induction ok with
  | empty => exact ⟨rfl,rfl⟩
  | cons _ _ ih => exact ⟨congrArg (List.cons _) ih.1,congrArg Nat.succ ih.2⟩

theorem Batch.memory (ok : Batch v ctx qs rs) (little : Bool) :
    Serial v.format (v.data little) (accesses v rs) zeros zeros ∧ Ordered (accesses v rs) := by
  induction ok with
  | empty => exact ⟨.nil,fun _ mem => by cases mem⟩
  | cons reply _ ih =>
    have seen : (v.data little).read zeros = 0 :=
      Objects.DataViews.pack_zero (fun _ => rfl) _ _ _
    refine ⟨.cons seen ⟨.read,rfl⟩ ih.1,?_⟩
    intro r mem
    cases mem with
    | head => rfl
    | tail _ more => exact ih.2 r more

theorem Batch.shared (ok : Batch v ctx qs rs) (little : Bool)
    (walk : Steps (initial (messages rs)) trace last) (done : Finished last)
    (weave : Merge (accesses v rs) (counterLog v (AsyncAtomicAgent.extra trace)) order) :
    ∃ t, Together v.format (v.data little) (v.counter little) order zeros t ∧
      (v.data little).read t = 0 ∧ (v.counter little).read t = 1 := by
  obtain ⟨_,right,one,_⟩ := AtomicAgent.finished_counter walk done v little
  obtain ⟨left,sc⟩ := ok.memory little
  rw [AsyncAtomicAgent.extra_read walk rfl done v] at weave
  have a : (v.data little).width = v.format.width := by cases v <;> rfl
  have b : (v.counter little).width = v.format.width := by cases v <;> rfl
  obtain ⟨t,realized,endData,endFlag⟩ := weave.interleave (AtomicAgent.separate v little).1
    (AtomicAgent.separate v little).2 left (AsyncAtomicAgent.extended v little right one) sc
    (AsyncAtomicAgent.ordered (AtomicAgent.counter_sc v trace) v) rfl rfl a b
  exact ⟨t,realized,endData.trans (Objects.DataViews.pack_zero (fun _ => rfl) _ _ _),
    endFlag.trans one⟩

theorem representative (v : View) (walk : Steps (initial (messages rs)) trace last)
    (done : Finished last) :
    Merge (accesses v rs) (counterLog v (AsyncAtomicAgent.extra trace))
      (AtomicAgent.timeline v (accesses v rs) (AsyncAtomicAgent.extra trace)) := by
  apply AtomicAgent.timeline_merged
  rw [AsyncAtomicAgent.extra_reports,AtomicAgent.published walk done,accesses,messages,
    List.length_map,List.length_map]
  exact Nat.le_refl _

end JsProof.Test262.AsyncAtomicFast
