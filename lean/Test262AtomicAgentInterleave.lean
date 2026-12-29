import Test262AtomicAgentCounter

/-!
Lift per-span serial traces to a common shared block. Disjointness protects every read and every byte outside both accessed locations.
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

/-- A relative order on the two atomic traces. This overapproximates
the real executions, including traces with a data action earlier than
the worker announces itself. Those extra orders have the same reads. -/
inductive Merge : List Record → List Record → List (Sum Record Record) → Prop where
  | nil : Merge [] [] []
  | data : Merge xs ys rest → Merge (x::xs) ys (.inl x :: rest)
  | counter : Merge xs ys rest → Merge xs (y::ys) (.inr y :: rest)

theorem merge_exists (xs ys : List Record) : ∃ order, Merge xs ys order := by
  induction xs with
  | nil =>
    induction ys with
    | nil => exact ⟨[],.nil⟩
    | cons _ _ ih =>
      obtain ⟨_,more⟩ := ih
      exact ⟨_,.counter more⟩
  | cons _ _ ih =>
    obtain ⟨_,more⟩ := ih
    exact ⟨_,.data more⟩

/-- Both projections update a single shared memory. -/
inductive Together (f : Format) (a b : Span) :
    List (Sum Record Record) → Bytes → Bytes → Prop where
  | nil : Together f a b [] h h
  | data : a.read h = x.prior → x.Checked f → x.call.step.atomic = true →
      Together f a b xs (x.commit a h) t → Together f a b (.inl x :: xs) h t
  | counter : b.read h = y.prior → y.Checked f → y.call.step.atomic = true →
      Together f a b xs (y.commit b h) t → Together f a b (.inr y :: xs) h t

theorem Together.unique (one : Together f a b xs h t)
    (other : Together f a b xs h u) : t = u := by
  induction one generalizing u with
  | nil => cases other; rfl
  | data _ _ _ _ ih => cases other with | data _ _ _ more => exact ih more
  | counter _ _ _ _ ih => cases other with | counter _ _ _ more => exact ih more

theorem Together.frame (ok : Together f a b xs h t)
    (left : a.Apart c) (right : b.Apart c) : c.read t = c.read h := by
  induction ok with
  | nil => rfl
  | data _ _ _ _ ih => exact ih.trans (Record.framed _ _ left)
  | counter _ _ _ _ ih => exact ih.trans (Record.framed _ _ right)

def Ordered (xs : List Record) := ∀ r ∈ xs, r.call.step.atomic = true

theorem Ordered.tail (ok : Ordered (x::xs)) : Ordered xs :=
  fun r mem => ok r (.tail x mem)

theorem Merge.interleave {f : Format} {a b : Span} {left right order}
    (weave : Merge left right order) (apart : a.Apart b) (apart' : b.Apart a)
    (l : Serial f a left l0 l1) (r : Serial f b right r0 r1)
    (lsc : Ordered left) (rsc : Ordered right)
    (seen : a.read h = a.read l0) (seen' : b.read h = b.read r0)
    (wa : a.width = f.width) (wb : b.width = f.width) :
    ∃ t, Together f a b order h t ∧ a.read t = a.read l1 ∧ b.read t = b.read r1 := by
  induction weave generalizing l0 r0 h with
  | nil => cases l; cases r; exact ⟨_,.nil,seen,seen'⟩
  | @data xs ys rest x _ ih =>
    cases l with
    | cons prior valid next =>
      have curr := seen.trans prior
      have equal := (Record.observes valid wa curr).trans (Record.observes valid wa prior).symm
      obtain ⟨t,tail,one,two⟩ := ih next r lsc.tail rsc equal ((x.framed h apart).trans seen')
      exact ⟨t,.data curr valid (lsc _ (.head _)) tail,one,two⟩
  | @counter xs ys rest y _ ih =>
    cases r with
    | cons prior valid next =>
      have curr := seen'.trans prior
      have equal := (Record.observes valid wb curr).trans (Record.observes valid wb prior).symm
      obtain ⟨t,tail,one,two⟩ := ih l next lsc rsc.tail ((y.framed h apart').trans seen) equal
      exact ⟨t,.counter curr valid (rsc _ (.head _)) tail,one,two⟩

theorem counter_sc (v : View) (es : List Event) : Ordered (counterLog v es) := by
  induction es with
  | nil => exact fun _ bad => by cases bad
  | cons e es ih =>
    intro r mem
    rw [counterLog,List.filterMap_cons] at mem
    cases op : counterOp v e with
    | none => rw [op] at mem; exact ih r mem
    | some head =>
      rw [op] at mem
      have valid : head.call.step.atomic = true := by cases e <;> cases op <;> rfl
      cases mem with
      | head => exact valid
      | tail _ more => exact ih r more

theorem interleaved (v : View) (little : Bool)
    (walk : Steps (initial reports) trace last) (done : Finished last)
    (left : Serial v.format (v.data little) records zeros h) (sc : Ordered records)
    (weave : Merge records (counterLog v trace) order) :
    ∃ t, Together v.format (v.data little) (v.counter little) order zeros t ∧
      (v.data little).read t = (v.data little).read h ∧ (v.counter little).read t = 1 := by
  obtain ⟨k,right,one,_⟩ := finished_counter walk done v little
  have a : (v.data little).width = v.format.width := by cases v <;> rfl
  have b : (v.counter little).width = v.format.width := by cases v <;> rfl
  obtain ⟨t,realized,endData,endFlag⟩ := weave.interleave (separate v little).1
    (separate v little).2 left right sc (counter_sc v trace) rfl rfl a b
  exact ⟨t,realized,endData,endFlag.trans one⟩

end JsProof.Test262.AtomicAgent
