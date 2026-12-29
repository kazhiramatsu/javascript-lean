import Test262AsyncAtomicFastRead

/-!
Expose the checkpoints associated with awaited reports. Every such checkpoint contains a pending resume and a fulfilled input promise.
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

/-- A snapshot records successful worker Atomics calls and reports
already published. The initial add counts as one call. -/
abbrev Point := Nat × Nat

def milestone (earlier : Nat) := (earlier + 2,earlier)

def checkpoints (n : Nat) : List Sent → List Point
  | [] => []
  | item::items =>
    let later := checkpoints (n+1) items
    if item.suspended then milestone n :: later else later

def expected (n : Nat) : List Report → List Point
  | [] => []
  | q::qs =>
    let later := expected (n+1) qs
    if q.suspended then milestone n :: later else later

theorem Batch.checkpoints (ok : Batch v ctx qs rs) (n : Nat) :
    AsyncAtomicFast.checkpoints n rs = expected n qs := by
  induction ok generalizing n with
  | empty => rfl
  | cons _ _ ih =>
    rw [AsyncAtomicFast.checkpoints,expected,ih]

theorem checkpoint_count (items : List Sent) (n : Nat) :
    (checkpoints n items).length = suspensions items := by
  induction items generalizing n with
  | nil => rfl
  | cons item items ih =>
    rw [checkpoints,suspensions]
    dsimp only
    cases item.suspended with
    | false =>
      change (checkpoints (n+1) items).length = 0 + suspensions items
      rw [ih,Nat.zero_add]
    | true =>
      change (_ :: checkpoints (n+1) items).length = 1 + suspensions items
      rw [List.length_cons,ih,Nat.add_comm]

/-- Each recorded worker suspension occurs after the corresponding
waitAsync call and before the send. Its fresh temporary promise is
settled and the next resume job carries exactly the string sent. -/
theorem checkpoint_reached {items : List Sent} (run : Worker s items xs t) (n : Nat)
    (member : m ∈ checkpoints n items) :
    ∃ (job : Response) (before during after : Ledger) (prior rest : List Sent),
      items = prior ++ (⟨true,job⟩ :: rest) ∧ m = milestone (n + prior.length) ∧
      AsyncAtomicAgent.read before true job.answer.string [] = some during ∧
      during.queue = [AsyncAtomicAgent.resuming job.answer.string] ∧
      during.lookup before.fresh = some (.settled (message job.answer.string)) ∧
      AsyncAtomicAgent.present during job.answer.string = some after ∧
      ∃ remaining, Worker after rest remaining t := by
  induction run generalizing n with
  | done => cases member
  | @send s item u items tail z step rest ih =>
    have later (mem : m ∈ checkpoints (n+1) items) :
        ∃ (job : Response) (before during after : Ledger) (prior suffix : List Sent),
          item::items = prior ++ (⟨true,job⟩ :: suffix) ∧ m = milestone (n + prior.length) ∧
          AsyncAtomicAgent.read before true job.answer.string [] = some during ∧
          during.queue = [AsyncAtomicAgent.resuming job.answer.string] ∧
          during.lookup before.fresh = some (.settled (message job.answer.string)) ∧
          AsyncAtomicAgent.present during job.answer.string = some after ∧
          ∃ remaining, Worker after suffix remaining z := by
      obtain ⟨job,b,d,a,p,r,eq,point,state⟩ := ih _ mem
      refine ⟨job,b,d,a,item::p,r,congrArg (List.cons item) eq,?_,state⟩
      rw [point,List.length_cons,Nat.add_assoc,Nat.add_comm 1]
    cases step with
    | direct => exact later member
    | waited call value ready _ next =>
      change m ∈ milestone n :: checkpoints (n+1) items at member
      cases member with
      | head => exact ⟨_,_,_,_,[],items,rfl,rfl,call,ready,value,next,_,rest⟩
      | tail _ nextMember => exact later nextMember

end JsProof.Test262.AsyncAtomicFast
