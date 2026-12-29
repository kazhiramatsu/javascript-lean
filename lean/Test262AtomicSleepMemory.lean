import Test262AtomicSleepQueue

/-!
Blocking safeBroadcast has no post-read of the readiness counter. Give one successful poll after any finite number of misses. The independent worker's wait uses exactly one data read. The parent operation and the increment use the same SC records as their asynchronous counterparts.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AtomicSleep
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number Datum)
open AtomicAccess (Read)
open Objects.DataViews (Format Span Bytes zeros residue)
open AtomicCell (Scalar Record Serial)
open AtomicImmediate (inspected Answer)
open AtomicAgent (View Steps)
open AtomicNotify (Effect Waiter)
open AtomicSuspend (admit resume2023 expiration syncTail2025 notified)
open AsyncAtomicWake (Action Mutation Store Actions Place fresh
  Clock Sample Measured limit branch branch_iff Branch reports traffic finish)

open AtomicAgent (Merge Together mark counterLog Event initial)


def spins : Nat → List Event → List Event
  | 0,t => t
  | i+1,t => .load false::spins i t

theorem spun (ok : Steps (initial messages) trace t) (n : Nat) :
    Steps (initial messages) (spins n trace) t := by
  induction n with
  | zero => exact ok
  | succ _ ih => exact .cons (.spin rfl rfl) ih

def syncOrder (v : View) (op : Action) (place : Place) : List (Sum Record Record) :=
  let yes := Sum.inr (inspected v.layout 1)
  .inr (mark v) :: match place with
    | .beforeWait => yes :: (dataLog v op place).map .inl
    | _ => .inl (inspected v.layout 0) :: yes :: (writes v op).map .inl

def order (v : View) (op : Action) (place : Place) : Nat → List (Sum Record Record)
  | 0 => syncOrder v op place
  | n+1 => .inr (inspected v.layout 0)::order v op place n

theorem cancelOne {xs ys : List α} (h : xs ++ [x] = ys ++ [x]) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y rest => cases rest <;> cases h
  | cons a xs ih =>
    cases ys with
    | nil => cases xs <;> cases h
    | cons b ys =>
      rw [List.cons_append,List.cons_append] at h
      obtain ⟨rfl,t⟩ := List.cons.inj h
      exact congrArg (List.cons _) (ih t)

theorem single_load (v : View) (r : Sample) (a : Answer) (e : Branch)
    (first second : Bool) (i j : Nat) :
    counterLog v (traffic r a e first second i j) = [mark v,inspected v.layout 1] := by
  have both := AsyncAtomicWake.counterReads v r a e first second i j
  exact cancelOne (show counterLog v (traffic r a e first second i j) ++
      [inspected v.layout 1] = [mark v,inspected v.layout 1] ++ [inspected v.layout 1] from both)

theorem merged (v : View) (op : Action) (place : Place) (r : Sample) (a : Answer)
    (e : Branch) (first second : Bool) (i j polls : Nat) :
    Merge (dataLog v op place) (counterLog v (spins polls (traffic r a e first second i j)))
      (order v op place polls) := by
  induction polls with
  | zero =>
    rw [spins,single_load]
    cases place with
    | beforeWait =>
      cases op with
      | none => exact .counter (.counter (.data .nil))
      | some => exact .counter (.counter (.data (.data .nil)))
    | asleep | afterTimeout =>
      cases op with
      | none => exact .counter (.data (.counter .nil))
      | some => exact .counter (.data (.counter (.data .nil)))
  | succ _ ih => exact .counter ih

structure Physical (v : View) (op : Action) (place : Place) (little : Bool)
    (sequence : List (Sum Record Record)) (h : Bytes) : Prop where
  together : Together v.format (v.data little) (v.counter little) sequence zeros h
  data : (v.data little).read h = bytesAfter v op
  value : v.format.interpret ((v.data little).read h) = result op
  active : (v.counter little).read h = 1

/-- Byte effects are the same for every merge of the two projected histories.
Only source-causal merges are used to witness executions. -/
theorem physical (little : Bool) (steps : Steps (initial messages) trace t)
    (one : t.active = true)
    (weave : Merge (dataLog v op place) (counterLog v trace) sequence) :
    ∃ h, Physical v op place little sequence h := by
  obtain ⟨k,memory,counter⟩ := AtomicAgent.counter_memory steps v little
    (h := zeros) (by cases v <;> cases little <;> rfl)
  rw [one] at counter
  obtain ⟨_,left,data⟩ := logged v little op place
  have size : (v.data little).width = v.format.width := by cases v <;> rfl
  have width : (v.counter little).width = v.format.width := by cases v <;> rfl
  have far := AtomicAgent.separate v little
  obtain ⟨h,combined,resultWord,flag⟩ := weave.interleave far.1 far.2 left memory
    (serial v op place) (AtomicAgent.counter_sc v trace) (h := zeros) rfl rfl size width
  exact ⟨_,combined,resultWord.trans data,by rw [resultWord,data,decoded],flag.trans counter⟩

theorem access (v : View) (op : Action) :
    AtomicAccess.access .wait v.layout.target AtomicCell.firstIndex () =
      (.ok ⟨v.layout.fixed.record,0,0⟩,()) ∧
    AtomicAccess.access .notify v.layout.target AtomicCell.firstIndex () =
      (.ok ⟨v.layout.fixed.record,0,0⟩,()) ∧
    ∀ m, op = some m →
      AtomicAccess.access (step v m).operation v.layout.target AtomicCell.firstIndex () =
        (.ok ⟨v.layout.fixed.record,0,0⟩,()) :=
  ⟨(AtomicAgent.access v).2.2.2.1,(AtomicAgent.access v).2.2.2.2,fun m _ => by cases m <;> cases v <;> rfl⟩

end JsProof.Test262.AtomicSleep
