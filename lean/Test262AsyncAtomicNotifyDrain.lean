import Test262AsyncAtomicNotifyResolve

/-!
The one-promise observer and the Promise.all observer drain different queues. In both, an assertion failure reaches the rejection reaction and cannot be mistaken for successful completion.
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

open AsyncAtomicImmediate (examine)

def discharge (s : Ledger) (n : Nat) (checks : List Assertion) : Option ResultLog := do
  let (t,xs) ← collect n s []
  let u ← examine t xs checks
  signal u

theorem collected (ok : Ready (answers (n+1)) s) (checks : List Assertion) :
    ∃ report, discharge s (n+1) checks = some report ∧ Delivered (answers (n+1)) checks report := by
  have run : During s 3 [] (notifiedValue :: answers n) :=
    ⟨by decide,ok.fifo,ok.first,ok.second,ok.last,ok.clean,ok.pending⟩
  obtain ⟨t,actions,stage⟩ := run.collect_all
  rw [length_answers] at actions
  obtain ⟨_,out,inspected,sent,done⟩ := stage.sends (answers (n+1)) checks
  exact ⟨out,repack actions (repack inspected sent),done⟩

structure Many (n : Nat) (checks : List Assertion) (out : ResultLog) : Prop where
  pending : ∃ s t, attach n = some s ∧ Armed s n ∧
    deliver s (signals 3 n) = some t ∧ Ready (answers n) t ∧
    Slice .resolved t 3 0 n ∧ discharge t n checks = some out
  done : Delivered (answers n) checks out

theorem many_total (n : Nat) (checks : List Assertion) :
    ∃ out, Many (n+1) checks out := by
  obtain ⟨s,run,before⟩ := armed (n+1)
  obtain ⟨t,sent,ready,settled⟩ := before.notified
  obtain ⟨out,ran,final⟩ := collected ready checks
  exact ⟨out,⟨s,t,run,before,sent,ready,settled,ran⟩,final⟩

theorem Many.unique (first : Many n checks out) (other : Many n checks alt) : out = alt := by
  obtain ⟨s,t,started,_,sent,_,_,run⟩ := first.pending
  obtain ⟨u,v,opened,_,resolved,_,_,ran⟩ := other.pending
  cases Option.some.inj (started.symm.trans opened)
  cases Option.some.inj (sent.symm.trans resolved)
  exact Option.some.inj (run.symm.trans ran)

/-- A direct then subscribes to the wait promise itself at id zero.
Its successful branch sees the primitive string, with no array wrapper. -/
def direct (s : Ledger) (checks : List Assertion) : Option Ledger := do
  let (.examine,.fulfilled (.scalar x))::tail := s.queue | none
  (shift s tail).settle 1 (asserted [x] checks)

structure Single (checks : List Assertion) (out : ResultLog) : Prop where
  pending : ∃ s t u, listen reserved = some s ∧ s.queue = [] ∧
    s.lookup 0 = some (.pending [.examine]) ∧ deliver s (signals 0 1) = some t ∧
    t.queue = [(.examine,fulfilled)] ∧ direct t checks = some u ∧ signal u = some out
  once : out.reports = [asserted [notifiedValue] checks]
  first : out.ledger.lookup 0 = some (.settled fulfilled)
  second : out.ledger.lookup 1 = some (.settled (asserted [notifiedValue] checks))
  last : out.ledger.lookup 2 = some (.settled unitResult)
  empty : out.ledger.queue = []
  clean : out.ledger.unhandled = []

theorem single_total (checks : List Assertion) : ∃ report, Single checks report := by
  let s := (reserved.put 0 (.pending [.examine])).put 1 (.pending [.signal])
  let t := s.notify 0 [.examine] fulfilled
  let r := asserted [notifiedValue] checks
  let u := (shift t []).notify 1 [.signal] r
  let v := (shift u []).notify 2 [] unitResult
  have emit : r.supported = true := by unfold r asserted; split <;> rfl
  have next : (shift t []).lookup 1 = some (.pending [.signal]) := rfl
  have last : (shift u []).lookup 2 = some (.pending []) := rfl
  refine ⟨⟨v,[r]⟩,⟨s,t,u,rfl,rfl,rfl,rfl,rfl,?_,?_⟩,rfl,rfl,rfl,rfl,rfl,?_⟩
  · exact Async.State.settle_pending next r emit
  · exact repack (Async.State.settle_pending last _ rfl) rfl
  · change (if r.isRejection && false then 1 :: ([] : List Nat) else []) = []
    rw [Bool.and_false]
    rfl

theorem Single.unique (first : Single checks out) (other : Single checks alt) : out = alt := by
  obtain ⟨_,_,_,a,_,_,b,_,c,d⟩ := first.pending
  obtain ⟨_,_,_,w,_,_,x,_,y,z⟩ := other.pending
  cases Option.some.inj (a.symm.trans w)
  cases Option.some.inj (b.symm.trans x)
  cases Option.some.inj (c.symm.trans y)
  exact Option.some.inj (d.symm.trans z)

theorem Single.once_iff (ok : Single checks out) :
    out.reports = [unitResult] ↔ Verified [notifiedValue] checks := by
  rw [ok.once,← asserted_iff]
  exact ⟨fun eq => (List.cons.inj eq).1,fun eq => by rw [eq]⟩

end JsProof.Test262.AsyncAtomicNotify
