import Test262AtomicFifoDevice

/-!
A compositional byte-store witness for either client. A dedicated spin slot can be opened only once for each distinct member. A shared lock returns to zero before its next owner and preserves the wait word and total count.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AtomicFifo
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number Datum)
open AtomicAccess (Read)
open Objects.DataViews (Format Span Bytes zeros residue)
open AtomicCell (Scalar Record Serial)
open AtomicAgent (View)
open AtomicImmediate (inspected)
open AtomicNotify (Effect Waiter Count)
open AtomicWaitGate (Layout)

open AtomicRetry (Notice Arg)


open AtomicBatch (held called park)
open AtomicNotify (State notify)

open AtomicRetry (Ready Joint)

private theorem opposite {a b : Span} (apart : a.Apart b) : b.Apart a := by
  rcases apart with ne|before|after
  · exact .inl (Ne.symm ne)
  · exact .inr (.inr before)
  · exact .inr (.inl after)

private theorem between (little : Bool) (a : i ∈ agents) (b : j ∈ agents) (ne : i ≠ j) :
    (Kind.spin.span little (1+i)).Apart (Kind.spin.span little (1+j)) := by
  have three {n} (inside : n ∈ agents) : n = 0 ∨ n = 1 ∨ n = 2 := by
    simpa only [agents,List.mem_cons,List.not_mem_nil,or_false] using inside
  rcases three a with rfl|rfl|rfl <;>
    rcases three b with rfl|rfl|rfl <;>
    first | exact (ne rfl).elim | exact .inr (.inl (of_decide_eq_true rfl))
          | exact .inr (.inr (of_decide_eq_true rfl))

def Available (k : Kind) (little : Bool) (ids : List Nat) (h : Bytes) :=
  ∀ i ∈ ids, (k.span little (k.gate i)).read h = 0

inductive Admission (k : Kind) (little : Bool) (polls : Nat → Nat) :
    List Nat → Bytes → Bytes → Prop where
  | nil : Admission k little polls [] h h
  | grant : Serial k.view.format (k.span little (k.gate i)) (k.turn (polls i)) h mid →
      Admission k little polls ids mid t → Admission k little polls (i::ids) h t

variable {k : Kind} {little : Bool}

theorem admit (polls : Nat → Nat) (valid : ∀ i ∈ ids, i ∈ agents)
    (order : k = .spin → List.Nodup ids) (available : Available k little ids h) :
    ∃ t, Admission k little polls ids h t ∧ (k.span little 0).read t = (k.span little 0).read h ∧
      (k.span little k.counter).read t = (k.span little k.counter).read h := by
  induction ids generalizing h with
  | nil => exact ⟨h,.nil,rfl,rfl⟩
  | cons i ids ih =>
    have inside := valid i (.head _)
    obtain ⟨mid,serial,last,waiter,count⟩ :=
      turn_commit k little inside (available _ (.head _)) (polls i)
    have rest : Available k little ids mid := by
      intro j mem
      cases k with
      | lock b => exact last
      | spin =>
        have diff : i ≠ j := fun same => (List.nodup_cons.mp (order rfl)).1 (same ▸ mem)
        have disjoint := between little inside (valid _ (.tail _ mem)) diff
        exact (serial.frame disjoint).trans (available _ (.tail _ mem))
    obtain ⟨t,tail,same,other⟩ := ih (fun _ m => valid _ (.tail _ m))
      (fun e => (List.nodup_cons.mp (order e)).2) rest
    exact ⟨t,.grant serial tail,same.trans waiter,other.trans count⟩

def Physical (k : Kind) (little : Bool) (firsts registered : List Nat) :=
  ∃ rs start prepared, Ready k.view 3 0 rs ∧
    Serial k.view.format (k.span little k.counter) rs zeros start ∧
    Admission k little (fun _ => 0) firsts start prepared ∧
    (k.span little k.counter).read prepared = 3 ∧
    Joint (k.cells little) (registered.map Sum.inl) prepared prepared

theorem readAll (k : Kind) (clear : (k.span little 0).read t = 0) (ids : List Nat) :
    Joint (k.cells little) (ids.map Sum.inl) t t := by
  induction ids with
  | nil => exact .nil
  | cons i ids ih => exact .enter clear ⟨.read,rfl⟩ rfl ih

/-- One concrete interleaving for either endian choice. It delays
registration until every initial report has been received. -/
theorem physical (initial : ValidOrder k firsts) (little : Bool) (registered : List Nat) :
    Physical k little firsts registered := by
  have zero (i) : (k.span little i).read zeros = 0 :=
    Objects.DataViews.pack_zero (fun _ => rfl) _ _ _
  obtain ⟨rs,_,_,ready,_⟩ := readiness k little registered
  obtain ⟨start,serial,three⟩ :=
    ready.serial (Nat.le_succ 3) _ (k.cells little).width (zero k.counter)
  have inside : ∀ i ∈ firsts, i ∈ agents := fun _ m => initial.1.mem_iff.mp m
  have control : k = .spin → firsts.Nodup := by
    intro tag
    rw [initial.2 tag]
    decide
  have free : Available k little firsts start := by
    intro i mem
    exact (serial.frame (opposite (single k little (inside i mem)).2.1)).trans (zero _)
  obtain ⟨prepared,steps,waiter,count⟩ := admit (fun _ => 0) inside control free
  have clear : (k.span little 0).read prepared = 0 :=
    waiter.trans ((serial.frame ((k.cells little).separate 0)).trans (zero 0))
  exact ⟨rs,start,prepared,ready,serial,steps,count.trans three,readAll k clear _⟩

end JsProof.Test262.AtomicFifo
