import Test262AsyncAtomicLocationIndex

/-!
A single byte-addressed memory under the specified sequentially consistent linearization. Wait reads include the worker identity. Counter operations at index four preserve both wait words for every interleaving, including arbitrary finite readiness prefixes.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncAtomicLocation
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number Datum)
open AtomicAccess (Read)
open Objects.DataViews (Format Span Bytes zeros residue)
open AtomicCell (Scalar Step Reply Record Serial Transfer)
open AtomicAgent (View)
open AtomicImmediate (area fmt inspected)
open AtomicNotify (Effect Waiter)
open AsyncAtomicNotify (sleeper notifiedText)
open AsyncAtomicAgent (Ledger message unit)
open Async (Outcome)
open AsyncAtomicRace (Clock Serviced Polling Repeated First clear pending sent failed Caught)
open AsyncAtomicPair (Agent expected second counters)
open AtomicWaitGate (Layout)

open AsyncAtomicPair (afterOne)
open AtomicAgent (Ordered)

theorem counter (v : View) (little : Bool) (i j : Nat) :
    ∃ h, Serial v.format (count v little) (counters v j i) zeros h ∧
      (count v little).read h = 2 := by
  have initial : (count v little).read zeros = 0 :=
    Objects.DataViews.pack_zero (fun _ => rfl) _ _ _
  have width : (count v little).width = v.format.width := by cases v <;> rfl
  let k := (AtomicAgent.mark v).commit (count v little) zeros
  let h := (second v).commit (count v little) k
  have seen : (count v little).read k = 1 :=
    Record.observes (AtomicAgent.marked v) width initial
  have ready : (count v little).read h = 2 :=
    Record.observes (AsyncAtomicPair.increment v).1 width seen
  have tail : Serial v.format (count v little) (afterOne v j) k h := by
    induction j with
    | zero =>
      exact .cons seen (AsyncAtomicPair.increment v).1
        (.cons ready ⟨.read,rfl⟩ (.cons ready ⟨.read,rfl⟩ .nil))
    | succ _ ih => exact .cons seen ⟨.read,rfl⟩ ih
  refine ⟨h,?_,ready⟩
  induction i with
  | zero => exact .cons initial (AtomicAgent.marked v) tail
  | succ _ ih => exact .cons initial ⟨.read,rfl⟩ ih

abbrev Entry := Sum Agent Record

inductive Weave : List Agent → List Record → List Entry → Prop where
  | nil : Weave [] [] []
  | enter : Weave xs ys rest → Weave (x::xs) ys (.inl x::rest)
  | load : Weave xs ys rest → Weave xs (y::ys) (.inr y::rest)

def zeroReads (v : View) (little : Bool) (h : Bytes) :=
  ∀ x, (data v little x).read h = 0

inductive Together (v : View) (little : Bool) : List Entry → Bytes → Bytes → Prop where
  | nil : Together v little [] h h
  | enter : (data v little x).read h = 0 →
      (inspected (layout v) 0).Checked v.format →
      (inspected (layout v) 0).call.step.atomic = true →
      Together v little rest ((inspected (layout v) 0).commit (data v little x) h) t →
      Together v little (.inl x::rest) h t
  | change : (count v little).read h = y.prior → y.Checked v.format →
      y.call.step.atomic = true → Together v little rest (y.commit (count v little) h) t →
      Together v little (.inr y::rest) h t

theorem Together.unique (one : Together v little log h k)
    (other : Together v little log h t) : k = t := by
  induction one generalizing t with
  | nil => cases other; rfl
  | enter _ _ _ _ ih | change _ _ _ _ ih =>
    cases other
    exact ih (by assumption)

theorem read_zero (v : View) :
    (inspected (layout v) 0).Checked v.format ∧
    v.format.box (inspected (layout v) 0).reply.result = (v.word 0).value := by
  cases v <;> exact ⟨⟨.read,rfl⟩,rfl⟩

theorem Weave.correct (steps : Weave xs ys log)
    (right : Serial v.format (count v little) ys h t)
    (sc : Ordered ys) (dataZero : zeroReads v little h) :
    Together v little log h t ∧ zeroReads v little t := by
  induction steps generalizing h with
  | nil => cases right; exact ⟨.nil,dataZero⟩
  | enter _ ih =>
    obtain ⟨trace,frame⟩ := ih right sc dataZero
    exact ⟨.enter (dataZero _) (read_zero _).1 rfl trace,frame⟩
  | @load _ _ _ y _ ih =>
    cases right with
    | cons prior call more =>
      obtain ⟨trace,frame⟩ := ih more sc.tail
        (fun x => (y.framed h (cell v little x).2.2.2.1).trans (dataZero x))
      exact ⟨.change prior call (sc _ (.head _)) trace,frame⟩

theorem physical (v : View) (little : Bool)
    (steps : Weave xs (counters v j i) log) :
    ∃ t, Together v little log zeros t ∧ zeroReads v little t ∧ (count v little).read t = 2 := by
  obtain ⟨t,right,two⟩ := counter v little i j
  obtain ⟨execution,frame⟩ := steps.correct right (AsyncAtomicPair.atomic v j i).1
    (fun _ => Objects.DataViews.pack_zero (fun _ => rfl) _ _ _)
  exact ⟨t,execution,frame,two⟩

end JsProof.Test262.AsyncAtomicLocation
