import Test262AsyncAtomicNotifyWaiters

/-!
Resolve same-agent capabilities in waiter order. The ledger initially has no queued callbacks and all inputs remain pending. Signaling enqueues one reaction per waiter. Duplicate signals cannot enqueue another reaction.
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

def deliver (s : Ledger) : List Effect → Option Ledger
  | [] => some s
  | .resolve j value::xs => do
    let t ← s.settle j (.fulfilled (.scalar (.text value)))
    deliver t xs
  | _ => none

theorem resolve_all (ok : Slice .registered s j i n) :
    ∃ t, deliver s (signals j n) = some t ∧ Frame s t j ∧
      t.queue = s.queue ++ sequence i j (answers n) ∧ Slice .resolved t j i n := by
  induction n generalizing s j i with
  | zero => exact ⟨s,rfl,⟨fun _ _ => rfl,rfl,rfl⟩,(List.append_nil _).symm,True.intro⟩
  | succ n ih =>
    let u := s.notify j [.slot i (j+1)] fulfilled
    have rest : Slice .registered u (j+2) (i+1) n :=
      ok.2.2.frame fun k high => s.notify_preserves _ _ _ _ (Nat.ne_of_lt
        (Nat.lt_of_lt_of_le (Nat.lt_succ_of_lt (Nat.lt_succ_self _)) high))
    obtain ⟨t,ran,kept,jobs,more⟩ := ih rest
    refine ⟨t,repack (Async.State.settle_pending ok.1 _ rfl) ran,⟨?_,kept.unhandled,kept.next⟩,
      ?_,?_,?_,more⟩
    · intro k low
      exact (kept.saved _ (Nat.lt_succ_of_lt (Nat.lt_succ_of_lt low))).trans
        (s.notify_preserves _ _ _ _ (Nat.ne_of_gt low))
    · rw [jobs]
      change (s.queue ++ [entry i (j+1) notifiedValue]) ++ sequence (i+1) (j+2) (answers n) = _
      rw [List.append_assoc]
      rfl
    · exact (kept.saved _ (Nat.lt_succ_of_lt (Nat.lt_succ_self _))).trans (s.put_here _ _)
    · exact (kept.saved _ (Nat.lt_succ_self _)).trans
        ((s.notify_preserves _ _ _ _ (Nat.ne_of_lt (Nat.lt_succ_self _))).trans ok.2.1)

theorem duplicate_ignored {s : Ledger} (ok : Slice .resolved s j i n) :
    deliver s (signals j n) = some s := by
  induction n generalizing j i with
  | zero => rfl
  | succ n ih =>
    exact repack (Async.State.settle_ignored ok.1 _) (ih ok.2.2)

def configure (p : Phase) (s : Ledger) (n : Nat) :=
  Slice p s 3 0 n ∧ s.queue = [] ∧ s.unhandled = [] ∧
    ∀ j, j < 3 → s.lookup j = some (.pending [])

theorem configured (n : Nat) :
    ∃ s, subscribe (create reserved n) 3 0 n = some s ∧ configure .registered s n := by
  obtain ⟨s,ok,kept,jobs,entries⟩ := subscribed (create_slice reserved n 0)
  obtain ⟨queue,unhandled,low⟩ := create_keeps reserved n
  refine ⟨s,ok,entries,jobs.trans queue,kept.unhandled.trans unhandled,?_⟩
  intro j small
  rw [kept.saved _ small,low _ small]
  match j with
  | 0|1|2 => rfl
  | k+3 => exact False.elim (Nat.not_lt_of_ge (Nat.le_add_left 3 k) small)

structure Armed (s : Ledger) (n : Nat) : Prop where
  registered : Slice .registered s 3 0 n
  queue : s.queue = []
  clean : s.unhandled = []
  first : s.lookup 0 = some (.pending [.examine])
  second : s.lookup 1 = some (.pending [.signal])
  last : s.lookup 2 = some (.pending [])

def attach (n : Nat) : Option Ledger := do
  listen (← subscribe (create reserved n) 3 0 n)

theorem armed (n : Nat) : ∃ s, attach n = some s ∧ Armed s n := by
  obtain ⟨s,sub,registered,empty,clean,low⟩ := configured n
  let t := s.put 0 (.pending [.examine])
  let u := t.put 1 (.pending [.signal])
  have b : t.lookup 1 = some (.pending []) :=
    (s.put_other 0 1 _ (by decide)).trans (low 1 (by decide))
  refine ⟨u,repack sub ?_,?_,empty,clean,?_,t.put_here _ _,?_⟩
  · rw [listen,Async.State.subscribe_pending (low 0 (by decide))]
    exact Async.State.subscribe_pending b _
  · apply registered.frame
    intro j hj
    have high := Nat.lt_of_lt_of_le (show 1 < 3 by decide) hj
    exact (t.put_other 1 _ _ (Nat.ne_of_lt high)).trans
      (s.put_other 0 _ _ (Nat.ne_of_lt (Nat.lt_trans (by decide) high)))
  · exact (t.put_other 1 0 _ (by decide)).trans (s.put_here _ _)
  · exact (t.put_other 1 2 _ (by decide)).trans
      ((s.put_other 0 2 _ (by decide)).trans (low _ (by decide)))

theorem Armed.notified (ok : Armed s (n+1)) :
    ∃ t, deliver s (signals 3 (n+1)) = some t ∧ Ready (answers (n+1)) t ∧
      Slice .resolved t 3 0 (n+1) := by
  obtain ⟨t,sent,kept,fifo,entries⟩ := resolve_all ok.registered
  rw [ok.queue,List.nil_append] at fifo
  exact ⟨t,sent,⟨rfl,fifo,(kept.saved 0 (by decide)).trans ok.first,
    (kept.saved 1 (by decide)).trans ok.second,(kept.saved 2 (by decide)).trans ok.last,
    kept.unhandled.trans ok.clean,entries.ignored⟩,entries⟩

end JsProof.Test262.AsyncAtomicNotify
