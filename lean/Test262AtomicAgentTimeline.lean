import Test262AtomicAgentWorker

/-!
Expand mailbox traces into actual atomic access order. In every finite prefix a successful continuation exists with all original reports and both final words.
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

def sent : List Event → List Text
  | [] => []
  | .send x::es => x::sent es
  | _::es => sent es

theorem Steps.produced (ok : Steps s events t) : s.future = sent events ++ t.future := by
  induction ok with
  | done => rfl
  | cons head _ ih =>
    cases head with
    | send _ _ future => dsimp only at ih; rw [future,ih]; rfl
    | spin | announce | see | miss | take | leave => exact ih

theorem published (walk : Steps (initial messages) trace last) (done : Finished last) :
    sent trace = messages := by
  have future := ((walk.preserves (initial_ok _)).closed done.exited).2
  have all := walk.produced
  rw [future,List.append_nil] at all
  exact all.symm

/-- Each data operation appears just before its report. Caught exceptions
stop before a memory read, so their two sends do not consume any record. -/
def timeline (v : View) : List Record → List Event → List (Sum Record Record)
  | _,[] => []
  | rs,.load b::xs => .inr (inspected v.layout (bit b)) :: timeline v rs xs
  | rs,.announce::xs => .inr (mark v) :: timeline v rs xs
  | r::rs,.send _::xs => .inl r :: timeline v rs xs
  | [],.send _::xs => timeline v [] xs
  | rs,_::xs => timeline v rs xs

theorem timeline_merged (v : View) (rs : List Record) (xs : List Event)
    (enough : rs.length ≤ (sent xs).length) :
    Merge rs (counterLog v xs) (timeline v rs xs) := by
  induction xs generalizing rs with
  | nil =>
    cases rs with
    | nil => exact .nil
    | cons => cases enough
  | cons e xs ih =>
    cases e with
    | load | announce => exact .counter (ih _ enough)
    | poll | leave | read => exact ih _ enough
    | send =>
      cases rs with
      | nil => exact ih _ (Nat.zero_le _)
      | cons => exact .data (ih _ (Nat.le_of_succ_le_succ enough))

theorem Executed.timeline (ok : Executed async v body summary)
    (walk : Steps (initial summary.messages) trace last) (done : Finished last) :
    Merge summary.accesses (counterLog v trace)
      (AtomicAgent.timeline v summary.accesses trace) := by
  apply timeline_merged
  rw [published walk done]
  cases ok with
  | leave | faults => exact Nat.zero_le _
  | write | decimal => exact Nat.le_refl _

theorem Executed.finishes (ok : Executed async v body summary)
    (walk : Steps (initial summary.messages) trace current) (little : Bool) :
    ∃ tail last t, Steps current tail last ∧ Finished last ∧
      last.received = summary.messages ∧
      Together v.format (v.data little) (v.counter little)
        (AtomicAgent.timeline v summary.accesses (trace ++ tail)) zeros t ∧
      (v.counter little).read t = 1 ∧
      (v.data little).read t =
        (v.data little).read (AtomicCell.commit (v.data little) summary.accesses zeros) := by
  obtain ⟨tail,last,rest,done,equal⟩ := progress walk
  have whole := walk.append rest
  obtain ⟨t,effects,data,counter,_⟩ := ok.shared little whole done (ok.timeline whole done)
  exact ⟨tail,last,t,rest,done,equal,effects,counter,data⟩

end JsProof.Test262.AtomicAgent
