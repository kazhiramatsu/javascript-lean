import Test262AtomicAgent

/-!
Relate the extra load in safeBroadcastAsync to a shared block with an independently scheduled worker.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncAtomicAgent
open Objects.DataViews (Format Span Bytes zeros residue)
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number Datum)
open AtomicAccess (Read)
open AtomicWaitGate (Layout)
open AtomicCell (Scalar Record Serial)
open AtomicImmediate (area fmt inspected)
open AtomicAgent (View Mail Event Steps Finished Body Summary Executed)
open Async (Outcome)

open AtomicAgent (initial counterLog Accounted Ordered Merge Together sent)

def extra : List Event → List Event
  | [] => []
  | .load true::tail => .load true :: .load true :: tail
  | e::tail => e::extra tail

theorem extra_reports (xs : List Event) : sent (extra xs) = sent xs := by
  induction xs with
  | nil => rfl
  | cons e xs rest =>
    cases e with
    | load b => cases b; exact rest; rfl
    | send x => exact congrArg (List.cons x) rest
    | read | poll | leave | announce => exact rest

theorem stable (walk : Steps s es t) (seen : s.observed = true)
    (on : s.active = true) (v : View) : counterLog v es = [] := by
  induction walk with
  | done => rfl
  | cons head _ ih =>
    cases head with
    | announce off => cases off.symm.trans on
    | see off _ | spin off _ => cases off.symm.trans seen
    | send | leave | miss | take => exact ih seen on

theorem extra_read (walk : Steps s es t) (waiting : s.observed = false)
    (done : Finished t) (v : View) :
    counterLog v (extra es) = counterLog v es ++ [inspected v.layout 1] := by
  induction walk with
  | done => cases waiting.symm.trans done.seen
  | @cons s e t rest u head tail ih =>
    cases head with
    | see off on =>
      have later := stable tail rfl on v
      change inspected v.layout 1 :: inspected v.layout 1 :: counterLog v rest =
        inspected v.layout 1 :: (counterLog v rest ++ [inspected v.layout 1])
      rw [later]
      rfl
    | spin => exact congrArg (List.cons (inspected v.layout 0)) (ih waiting done)
    | announce => exact congrArg (List.cons (AtomicAgent.mark v)) (ih waiting done)
    | send | leave | miss | take => exact ih waiting done

theorem extended (v : View) (little : Bool)
    (serial : Serial v.format (v.counter little) xs h k) (one : (v.counter little).read k = 1) :
    Serial v.format (v.counter little) (xs ++ [inspected v.layout 1]) h k := by
  induction serial with
  | nil => exact .cons one ⟨.read,rfl⟩ .nil
  | cons seen valid _ ih => exact .cons seen valid (ih one)

theorem ordered (sc : Ordered xs) (v : View) :
    Ordered (xs ++ [inspected v.layout 1]) := by
  induction xs with
  | nil =>
    intro r mem
    cases mem with
    | head => rfl
    | tail _ more => cases more
  | cons x xs ih =>
    intro r mem
    cases mem with
    | head => exact sc x (.head _)
    | tail _ more => exact ih sc.tail _ more

/-- The helper is allowed to yield after its first successful load.
For all total orders respecting the per-cell projections, the next load
reads the same value. This includes data actions between these loads. -/
theorem shared (ok : Executed true v body summary) (little : Bool)
    (walk : Steps (initial summary.messages) trace last) (done : Finished last)
    (weave : Merge summary.accesses (counterLog v (extra trace)) order) :
    ∃ t, Together v.format (v.data little) (v.counter little) order zeros t ∧
      (v.data little).read t =
        (v.data little).read (AtomicCell.commit (v.data little) summary.accesses zeros) ∧
      (v.counter little).read t = 1 := by
  obtain ⟨k,right,one,_⟩ := AtomicAgent.finished_counter walk done v little
  obtain ⟨_,left,sc⟩ := ok.memory little
  rw [extra_read walk rfl done v] at weave
  have a : (v.data little).width = v.format.width := by cases v <;> rfl
  have b : (v.counter little).width = v.format.width := by cases v <;> rfl
  obtain ⟨t,realized,endData,endFlag⟩ := weave.interleave (AtomicAgent.separate v little).1
    (AtomicAgent.separate v little).2 left (extended v little right one) sc
    (ordered (AtomicAgent.counter_sc v trace) v) rfl rfl a b
  rw [left.exact]
  exact ⟨t,realized,endData,endFlag.trans one⟩

/-- One concrete representative takes the second load before the next
worker event. The universal result above also covers all other merges. -/
theorem representative (ok : Executed true v body summary)
    (walk : Steps (initial summary.messages) trace last) (done : Finished last) :
    Merge summary.accesses (counterLog v (extra trace))
      (AtomicAgent.timeline v summary.accesses (extra trace)) := by
  apply AtomicAgent.timeline_merged
  rw [extra_reports,AtomicAgent.published walk done]
  cases ok with
  | leave | faults => exact Nat.zero_le _
  | write => exact Nat.le_refl _

end JsProof.Test262.AsyncAtomicAgent
