import Test262AtomicWatchQueue

/-!
Mail identity and permutation independently of asynchronous publication latency. The timeout worker emits B before W and consumes no wake intended for the other location.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AtomicWatch
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number Datum)
open AtomicAccess (Read)
open Objects.DataViews (Bytes zeros Span)
open AtomicAgent (View)
open AtomicNotify (Effect Waiter Count State)
open AtomicSuspend (resume2023 notified timed)
open AtomicBatch (held called)
open AtomicRetry (Ready Weave Joint Clear fresh)
open AtomicCell (Record Serial)
open AtomicImmediate (inspected)

def success : Text := ascii "A " ++ notified
def other : Text := ascii "B " ++ timed

def label (sees : Bool) : Text := ascii "W " ++
  (if sees then ascii "timeout after Atomics.notify" else ascii "timeout before Atomics.notify")

def reports (n : Nat) (sees : Bool) : List Text :=
  List.replicate n success ++ [other,label sees]

def Plan.canonical (p : Plan) := reports p.early.length p.observes

/-- Split the reporting order at the two publications of the B worker.
    Its marker load occurs between them. When it precedes notify, no
    indefinite wait has reported before the B message. -/
def group (ids : List Nat) := ids.map (fun _ => success)

def Published (p : Plan) (mail : List Text) :=
  ∃ l m r : List Nat, (l ++ (m ++ r)).Perm p.early ∧
    (p.position = .prior → l = []) ∧
    mail = group l ++ other::(group m ++ label p.observes::group r)

theorem canonical (p : Plan) :
    Published p (other :: label p.observes :: group p.early) :=
  ⟨[],[],p.early,.refl _,fun _ => rfl,rfl⟩

theorem group_size (ids : List Nat) : group ids = List.replicate ids.length success := by
  induction ids with
  | nil => rfl
  | cons x xs ih => exact congrArg (List.cons success) ih

theorem central (a b : Text) (l m r : List Text) :
    (l ++ a::(m ++ b::r)).Perm ((l ++ (m ++ r)) ++ [a,b]) := by
  have inner : (m ++ b::r).Perm (b::(m ++ r)) := List.perm_middle
  have both : (l ++ (m ++ b::r)).Perm (b::(l ++ (m ++ r))) :=
    (inner.append_left l).trans List.perm_middle
  have atHead : (l ++ a::(m ++ b::r)).Perm ([a,b] ++ (l ++ (m ++ r))) :=
    List.perm_middle.trans (.cons a both)
  exact atHead.trans List.perm_append_comm

theorem Published.order (ok : Published p mail) : mail.Perm p.canonical := by
  obtain ⟨l,m,r,ids,_,rfl⟩ := ok
  have msgs : (group l ++ (group m ++ group r)).Perm (group p.early) := by
    have all : (group (l ++ (m ++ r))).Perm (group p.early) := AtomicBatch.mapped _ ids
    rw [group,List.map_append,List.map_append] at all
    exact all
  have step := msgs.append_right [other,label p.observes]
  rw [group_size p.early] at step
  exact (central ..).trans step

theorem Published.count (ok : Published p mail) : mail.length = p.early.length + 2 := by
  have eq := ok.order.length_eq
  rw [Plan.canonical,reports,List.length_append,List.length_replicate] at eq
  exact eq

theorem partial_count (ok : Valid p) (published : Published p mail) :
    mail.length + p.late.length = 5 := by
  rw [published.count,Nat.add_right_comm,ok.schedule.amount]
  rfl

theorem message_bound (ok : Valid p) (published : Published p mail) :
    mail.length ≤ 5 := by
  rw [← partial_count ok published]
  exact Nat.le_add_right _ _

end JsProof.Test262.AtomicWatch
