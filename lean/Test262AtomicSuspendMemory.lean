import Test262AtomicSuspendSequence

/-!
A worker increments the counter once and finishes all wait calls before publishing any statuses. One valid projection places those reads together after the increment. The byte postcondition also holds for any interleaving preserving the two cell histories.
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

open AtomicAgent (counterLog sent)

def reads (v : View) : List Evaluated → List Record
  | [] => []
  | _::more => inspected v.layout 0 :: reads v more

theorem serial (v : View) (little : Bool) (xs : List Evaluated) :
    Serial v.format (v.data little) (reads v xs) zeros zeros ∧
    Ordered (reads v xs) ∧ (v.data little).read zeros = 0 := by
  have cleared : (v.data little).read zeros = 0 :=
    Objects.DataViews.pack_zero (fun _ => rfl) _ _ _
  induction xs with
  | nil => exact ⟨.nil,(fun _ h => by cases h),cleared⟩
  | cons x _ ih =>
    refine ⟨.cons cleared ⟨.read,rfl⟩ ih.1,?_,cleared⟩
    intro r hit
    cases hit with
    | head => rfl
    | tail _ member => exact ih.2.1 _ member

structure Addressed (v : View) : Prop where
  location : AtomicAccess.access .wait v.layout.target AtomicCell.firstIndex () =
    (.ok ⟨v.layout.fixed.record,0,0⟩,())
  integer : AtomicCell.integer v.format (v.word 0) = some 0
  observed : AtomicImmediate.compared v.layout 0 = 0 ∧
    (inspected v.layout 0).reply.result = 0
  usable :
    let l : Layout := ⟨v.layout.big,true,1⟩
    AtomicAccess.access .wait l.target AtomicCell.firstIndex () = (.ok ⟨l.fixed.record,0,0⟩,()) ∧
    AtomicImmediate.choose (AtomicImmediate.compared l 1)
      (inspected l 0).reply.result .infinity = some .mismatch
  notification : AtomicAccess.access .notify v.layout.target AtomicCell.firstIndex () =
    (.ok ⟨v.layout.fixed.record,0,0⟩,())

theorem accessible (v : View) : Addressed v :=
  ⟨(AtomicAgent.access v).2.2.2.1,by cases v <;> rfl,by cases v <;> exact ⟨rfl,rfl⟩,
    AtomicAgent.capability v.layout.big,(AtomicAgent.access v).2.2.2.2⟩

def Joint (v : View) (little : Bool) (order : List (Sum Record Record)) :=
  ∃ t, Together v.format (v.data little) (v.counter little) order zeros t ∧
    (v.data little).read t = 0 ∧ (v.counter little).read t = 1

theorem intervening (v : View) (little : Bool) (out : List Evaluated)
    (run : Steps (initial (messages out)) trace last) (done : Finished last)
    (sorted : Merge (reads v out) (counterLog v trace) order) :
    Joint v little order := by
  obtain ⟨empty,sc,clear⟩ := serial v little out
  obtain ⟨t,records,stable,counter⟩ := AtomicAgent.interleaved v little run done empty sc sorted
  exact ⟨t,records,stable.trans clear,counter⟩

def afterMark (v : View) (out : List Evaluated) :
    List AtomicAgent.Event → List (Sum Record Record)
  | [] => []
  | .load flag :: rest =>
    .inr (inspected v.layout (AtomicAgent.bit flag)) :: afterMark v out rest
  | .announce :: rest =>
    .inr (AtomicAgent.mark v) ::
      ((reads v out).map Sum.inl ++ (counterLog v rest).map Sum.inr)
  | _::rest => afterMark v out rest

theorem merge_tail (xs ys : List Record) :
    Merge xs ys (xs.map Sum.inl ++ ys.map Sum.inr) := by
  induction xs with
  | nil =>
    induction ys with
    | nil => exact .nil
    | cons _ _ ih => exact .counter ih
  | cons _ _ ih => exact .data ih

theorem projected (v : View) (out : List Evaluated)
    (run : Steps s trace last) (prior : s.active = false) (done : last.active = true) :
    Merge (reads v out) (counterLog v trace) (afterMark v out trace) := by
  induction run with
  | done => rw [prior] at done; cases done
  | cons step _ ih =>
    cases step with
    | spin => exact .counter (ih prior done)
    | announce => exact .counter (merge_tail _ _)
    | see _ yes | send yes _ _ | leave yes _ _ => rw [prior] at yes; cases yes
    | miss | take => exact ih prior done

theorem delivered (v : View) (out : List Evaluated) (little : Bool)
    (run : Steps (initial (messages out)) trace last) (done : Finished last) :
    sent trace = messages out ∧ last.received = messages out ∧
    Joint v little (afterMark v out trace) := by
  have active := ((run.preserves (AtomicAgent.initial_ok _)).closed done.exited).1
  exact ⟨AtomicAgent.published run done,AtomicAgent.received_all run done,
    intervening v little out run done (projected _ _ run rfl active)⟩

theorem progress (v : View) (out : List Evaluated) (little : Bool)
    (run : Steps (initial (messages out)) trace m) :
    ∃ tail last, Steps m tail last ∧ Finished last ∧
    last.received = messages out ∧ Joint v little (afterMark v out (trace ++ tail)) := by
  obtain ⟨tail,last,rest,done,all⟩ := AtomicAgent.progress run
  exact ⟨tail,last,rest,done,all,(delivered v out little (run.append rest) done).2.2⟩

end JsProof.Test262.AtomicSuspend
