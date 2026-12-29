import Test262AsyncAtomicExpiryRound

/-!
Each waiter finishes before the following probe. All reports, conversion callbacks, slot effects and promise settlements survive the rest of the chain.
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

def outputs (args : List Arg) : List Text := args.map (fun _ => expired)
def history (args : List Arg) := args.flatMap Arg.calls

inductive Chain (caller key : Nat) : Thread S → List Arg → List Text → Thread S → Prop where
  | empty : Chain caller key s [] [] s
  | report : Round caller key s a u → Chain caller key u rest xs t →
      Chain caller key s (a::rest) (expired::xs) t

theorem chain {s : Thread S} (valid : Valid s key) (caller : Nat) (args : List Arg) :
    ∃ t, Chain caller key s args (outputs args) t ∧ Valid t key := by
  induction args generalizing s with
  | nil => exact ⟨s,.empty,valid⟩
  | cons a rest ih =>
    obtain ⟨u,step,live⟩ := round valid caller a
    obtain ⟨t,tail,done⟩ := ih live
    exact ⟨_,.report step tail,done⟩

structure Summary (s : Thread S) (key : Nat) (args : List Arg) (t : Thread S) : Prop where
  calls : t.realm.extra = s.realm.extra ++ history args
  events : t.slots.events = s.slots.events ++ released s.ledger.fresh args
  fresh : t.ledger.fresh = s.ledger.fresh + args.length
  preserved : ∀ i, i < s.ledger.fresh → t.ledger.lookup i = s.ledger.lookup i
  paid : ∀ i, i < args.length →
      t.ledger.lookup (s.ledger.fresh + i) = some (.settled (message expired))
  other : ∀ k, k ≠ key → t.slots.waiting k = s.slots.waiting k
  objects : ∀ i obj, s.realm.node i = some obj → t.realm.node i = some obj
  state : t.slots.extra = s.slots.extra

theorem Chain.result {s t : Thread S} (path : Chain caller key s args xs t) :
    xs = outputs args ∧ Summary s key args t := by
  induction path with
  | empty =>
    exact ⟨rfl,(List.append_nil _).symm,(List.append_nil _).symm,rfl,fun _ _ => rfl,
      fun _ bad => False.elim (Nat.not_lt_zero _ bad),fun _ _ => rfl,fun _ _ hit => hit,rfl⟩
  | @report s a u rest xs t head _ ih =>
    obtain ⟨same,out⟩ := ih
    have effects := head.effect
    refine ⟨congrArg (List.cons _) same,?_,?_,?_,?_,?_,?_,?_,out.state.trans effects.state⟩
    · rw [out.calls,head.calls,List.append_assoc]
      rfl
    · rw [out.events,head.next,effects.output,List.append_assoc]
      rfl
    · rw [out.fresh,head.next,List.length_cons,Nat.add_assoc,Nat.add_comm 1]
    · intro i old
      have before : i < u.ledger.fresh := by rw [head.next]; exact Nat.lt_succ_of_lt old
      exact (out.preserved _ before).trans (head.other _ old)
    · intro i less
      cases i with
      | zero =>
        have before : s.ledger.fresh < u.ledger.fresh := by
          rw [head.next]
          exact Nat.lt_succ_self _
        exact (out.preserved _ before).trans head.settled
      | succ i =>
        have settled := out.paid _ (Nat.lt_of_succ_lt_succ less)
        rw [head.next,Nat.add_assoc,Nat.add_comm 1] at settled
        exact settled
    · exact fun k ne => (out.other _ ne).trans (effects.others _ ne)
    · exact fun _ _ hit => out.objects _ _ (head.objects _ _ hit)

theorem sameThread {s t : Thread S} (a : s.realm = t.realm) (b : s.ledger = t.ledger)
    (c : s.slots = t.slots) : s = t := by
  cases s; cases t; cases a; cases b; cases c; rfl

theorem Round.unique {s t u : Thread S} (a : Round caller key s arg t)
    (b : Round caller key s arg u) : t = u := by
  obtain ⟨x,t',q,one,_,_,step,_,endOne,heapOne⟩ := a.path
  obtain ⟨y,u',z,two,_,_,step',_,endTwo,heapTwo⟩ := b.path
  have equal := one.fresh.symm.trans two.fresh
  obtain ⟨id,heap⟩ := Prod.mk.inj equal
  cases id
  cases sameThread heap (Option.some.inj (one.observed.symm.trans two.observed))
    (one.registered.trans two.registered.symm)
  cases Option.some.inj (step.symm.trans step')
  exact sameThread (heapOne.trans heapTwo.symm) (Option.some.inj (endOne.symm.trans endTwo))
    (a.effect.unique b.effect)

theorem Chain.unique {s t u : Thread S} (a : Chain caller key s args xs t)
    (b : Chain caller key s args ys u) : xs = ys ∧ t = u := by
  induction a generalizing ys u with
  | empty => cases b; exact ⟨rfl,rfl⟩
  | report step _ ih =>
    cases b with
    | report next tail =>
      cases step.unique next
      obtain ⟨same,eq⟩ := ih tail
      exact ⟨congrArg (List.cons _) same,eq⟩

end JsProof.Test262.AsyncAtomicExpiry
