import Test262AsyncAtomicExpiryTimer

/-!
Install a new pending capability, await it and dispatch its precise timeout. Each step threads the actual worker heap and retains older promise settlements.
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

open AsyncAtomicFast (Active)
open AsyncAtomicAgent (resuming present popped)

structure Thread (S : Type) where
  realm : Realm
  ledger : Ledger
  slots : WaitState S

structure Valid (s : Thread S) (key : Nat) : Prop where
  active : Active s.ledger
  free : s.slots.waiting key = []
  objects : Linked s.realm

structure Pending (caller key : Nat) (s : Thread S) (a : Arg) (x : Exposed)
    (t : Thread S) : Prop where
  converted : Objects.Strings.toNumber ops s.realm a.input = some (.normal (.ofNat 1),record s.realm a)
  fresh : AsyncAtomicNotify.allocate prototypes s.ledger.fresh (record s.realm a) = (x,t.realm)
  saved : Present prototypes t.realm x
  sameId : x.capability = s.ledger.fresh
  registered : t.slots = add caller key s.ledger.fresh s.slots
  owns : t.slots.waiting key = [sleeper caller x.capability]
  observed : s.ledger.alloc.subscribe x.capability .resume = some t.ledger
  suspended : t.ledger.lookup x.capability = some (.pending [.resume])
  noJob : t.ledger.queue = []

theorem Pending.access {s t : Thread S} (ok : Pending caller key s a x t)
    (call : Objects.Calls (List Invocation)) :
    Objects.get call t.realm x.result AtomicImmediate.asyncKey (.object x.result) 1 =
      some (.normal (.primitive (.flag true)),t.realm) ∧
    Objects.get call t.realm x.result AtomicImmediate.valueKey (.object x.result) 1 =
      some (.normal (.object x.promise),t.realm) ∧ x.promise ≠ x.result :=
  ⟨(ok.saved.reads call).1,(ok.saved.reads call).2,ok.saved.distinct⟩

structure Round (caller key : Nat) (s : Thread S) (a : Arg) (out : Thread S) : Prop where
  path : ∃ x t queued,
    Pending caller key s a x t ∧
    fire caller key x.capability t.slots = some out.slots ∧
    Expired s.slots out.slots caller key x.capability ∧
    t.ledger.settle x.capability (message expired) = some queued ∧
    queued.queue = [resuming expired] ∧
    present queued expired = some out.ledger ∧ out.realm = t.realm
  next : out.ledger.fresh = s.ledger.fresh + 1
  settled : out.ledger.lookup s.ledger.fresh = some (.settled (message expired))
  other : ∀ i, i < s.ledger.fresh → out.ledger.lookup i = s.ledger.lookup i
  calls : out.realm.extra = s.realm.extra ++ a.calls
  objects : ∀ i obj, s.realm.node i = some obj → out.realm.node i = some obj

theorem round {s : Thread S} (valid : Valid s key) (caller : Nat) (a : Arg) :
    ∃ out, Round caller key s a out ∧ Valid out key := by
  let k := s.ledger.fresh
  let h := record s.realm a
  let x := (AsyncAtomicNotify.allocate prototypes k h).1
  let heap := (AsyncAtomicNotify.allocate prototypes k h).2
  obtain ⟨saved,eq,_,_,calls,nodes⟩ := AsyncAtomicNotify.allocated prototypes k h
  let u := s.ledger.alloc.put k (.pending [.resume])
  let queued := u.notify k [.resume] (message expired)
  let t : Thread S := ⟨heap,u,add caller key k s.slots⟩
  have subscribed : s.ledger.alloc.subscribe k .resume = some u :=
    Async.State.subscribe_pending s.ledger.allocated .resume
  have pending : Pending caller key s a x t :=
    ⟨converted valid.objects a,rfl,saved,eq,rfl,registers valid.free caller k,
      subscribed,s.ledger.alloc.put_here _ _,valid.active.queue⟩
  obtain ⟨w,timed⟩ := expires valid.free caller k
  let out : Thread S := ⟨heap,queue queued [],w⟩
  have job : queued.queue = [resuming expired] := by
    change s.ledger.queue ++ _ = _
    rw [valid.active.queue]
    rfl
  have other : ∀ i, i < s.ledger.fresh → out.ledger.lookup i = s.ledger.lookup i := by
    intro i old
    exact (u.notify_preserves k i [.resume] (message expired) (Nat.ne_of_gt old)).trans
      ((s.ledger.alloc.put_other k i _ (Nat.ne_of_gt old)).trans (s.ledger.alloc_preserves i old))
  have zero := (other 0 valid.active.ticket).trans valid.active.openHandler
  refine ⟨out,⟨⟨x,t,queued,pending,timed.fire,timed,?_,job,popped job,rfl⟩,
    rfl,u.put_here _ _,other,calls,nodes⟩,
    ⟨Nat.zero_lt_succ _,zero,rfl,valid.active.clean⟩,timed.empty,linked valid.objects a k⟩
  exact Async.State.settle_pending pending.suspended _ rfl

theorem Round.effect {s t : Thread S} (ok : Round caller key s a t) :
    Expired s.slots t.slots caller key s.ledger.fresh := by
  obtain ⟨_,_,_,wait,_,fired,_⟩ := ok.path
  rw [← wait.sameId]
  exact fired

end JsProof.Test262.AsyncAtomicExpiry
