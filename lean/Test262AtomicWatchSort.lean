import Test262AtomicWatchPublication

/-!
The text order of A, B, W is verified with the stable ArraySort relation, then all five expectations use the Test262 same-value operation.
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
open Objects
open AsyncAtomicPair (textual boxed)
open AtomicBatch (writes Pushed)

/-- The dense array in this client holds five entries. The original
    batch client used four as a bound. -/
theorem pushes {ss : List Text} (i : Nat) (short : n + ss.length ≤ 5) :
    Pushed i n ss (writes i n ss) := by
  induction ss generalizing n with
  | nil => exact .nil
  | cons s ss ih =>
    have size : n+1+ss.length ≤ 5 := by
      rw [List.length_cons,Nat.add_comm ss.length,← Nat.add_assoc] at short
      exact short
    have bound := Nat.le_trans (Nat.le_add_right (n+1) ss.length) size
    exact .more (Nat.le_trans bound (by decide)) (ArrayEnds.push i n [boxed s]) (ih size)

theorem sorted (sees : Bool) :
    ArraySort.Ordered textual ((reports 3 sees).map boxed) ((reports 3 sees).map boxed) := by
  apply ArraySort.sorted_iff.mp
  cases sees <;> kernel_rfl

def Seen (mail actual : List Text) :=
  (∀ i, Pushed i 0 mail (writes i 0 mail)) ∧
    ArraySort.Ordered textual (mail.map boxed) (actual.map boxed)

theorem seen (ok : Valid p) (posted : Published p mail) (complete : p.late = []) :
    Seen mail actual ↔ actual = reports 3 p.observes := by
  have same := posted.order
  rw [Plan.canonical,ok.count.mpr complete] at same
  have sortedActual := AtomicBatch.reordered (sorted p.observes) same
  constructor
  · intro observed
    exact AtomicBatch.boxed_injective (observed.2.unique sortedActual)
  · rintro rfl
    exact ⟨fun i => pushes i (by rw [Nat.zero_add]; exact message_bound ok posted),sortedActual⟩

/-- The first three A checks and the B check always agree after a
    successful count. The last comparison alone can fail. -/
theorem label_exact (seen : Bool) :
    Harness.same (.text (label seen)) (.text (label true)) = seen := by
  cases seen <;> kernel_rfl

theorem earlier :
    Harness.same (.text success) (.text success) = true ∧
    Harness.same (.text other) (.text other) = true := by
  constructor <;> kernel_rfl

def compare (a b : List Text) : Bool :=
  match a,b with
  | [],[] => true
  | x::xs,y::ys => Harness.same (.text x) (.text y) && compare xs ys
  | _,_ => false

theorem comparison (seen : Bool) : compare (reports 3 seen) (reports 3 true) = seen := by
  change compare [success,success,success,other,label seen]
    [success,success,success,other,label true] = seen
  simp only [compare,earlier.1,earlier.2,label_exact,Bool.true_and,Bool.and_true]

end JsProof.Test262.AtomicWatch
