import Test262SmTypedLocateCases

/-!
A filtered result is traversed using the ordinary for-of iterator. Each full pass runs the same receiver rejection matrix, constructor metadata and direction-specific search.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTypedLocate
open Objects
open Values (Datum Number Text)
open GeneratorMeta (V key num flag ascii)
open TypedArrays (Element)
open ByteConversions (Column)
open TypedArrayStates (target targetId)
open TypedArrayBrands (Entry)
open TypedArrayIndex (Snapshot)
open SmTypedMethods (Method Header Rejected Trap trapped installed)
open SmTypedMapped (Arg Permitted Born ReadyView allowed allowed_iff slot approve)
open SmTypedPoisonBuffer (trap)
open SmTypedSet (config live)
open SmTypedShell (Ctor roster order)
open SmTypedData (floating selected)
open DataViews (SmallFloat History Admits Update replay)

open SmTypedLoop (Literal drain Visits Completed)
open SmTypedFilter (subjects classify store)

structure Program where
  front : Block
  back : Block
  deriving Lean.ToExpr

def approved (p : Program) := valid false p.front && valid true p.back

-- The filtered array is an ordinary dense, mutable array. Read its
-- entries with @@iterator in filter order, without changing the var
-- binding used in the two loops over all constructors.
theorem eligible : Literal (selected.map Ctor.value) :=
  SmTypedLoop.drain_iff.mp (by kernel_rfl)

def each (b : Block) (last : Bool) (c : Ctor) (_ _ : Unit) := Filtered b last c

theorem selected_loop (ok : Qualified last b) :
    Completed Ctor.value (each b last) selected () () := by
  refine SmTypedLoop.completed_iff.mpr ⟨eligible,?_⟩
  suffices ∀ xs, (∀ c ∈ xs, c ∈ selected) →
      Visits (each b last) xs () () from this selected (fun _ hit => hit)
  intro xs
  induction xs with
  | nil => exact fun _ => .done
  | cons c xs ih =>
    intro subset
    exact .more (filtered ok (subset c (.head _))) (ih fun x hx => subset x (.tail _ hx))

structure Executed (last : Bool) (b : Block) : Prop where
  correct : Qualified last b
  ordinary : SmTypedShell.Complete .any (Outer b last) 10
  filtered : ∃ t, ArrayCallback.DenseFilter.Filtered FunctionNew.deny (store subjects) t 1 2
    classify (some 0) subjects (selected.map Ctor.value)
  decimals : Completed Ctor.value (each b last) selected () ()
  checked : ∀ c ∈ selected, Filtered b last c

theorem executed (ok : Qualified last b) : Executed last b :=
  ⟨ok,SmTypedShell.complete_iff.mpr fun _ mem => outer ok mem,SmTypedFilter.filtered,
    selected_loop ok,fun _ hit => filtered ok hit⟩

structure Runs (p : Program) : Prop where
  forward : Executed false p.front
  backward : Executed true p.back

theorem approved_iff : approved p = true ↔ Runs p := by
  rw [approved,Bool.and_eq_true,valid_iff,valid_iff]
  exact ⟨fun h => ⟨executed h.1,executed h.2⟩,
    fun h => ⟨h.forward.correct,h.backward.correct⟩⟩

-- Verify every individual call against the same parsed block. Reassemble
-- the conjunction without reducing the entire program in one proof.
def rest (b : Block) : Nat → List Item
  | 0 => b.rows
  | k+1 => (rest b k).tail

def checkAt (last : Bool) (b : Block) (n : Nat) : Bool :=
  match rest b n with
  | [] => false
  | it::_ => it.check last

def allAt (last : Bool) (b : Block) (n : Nat) := (rest b n).all (Item.check last)

theorem prior {last b i} (head : checkAt last b i = true)
    (tail : allAt last b (i+1) = true) : allAt last b i = true := by
  unfold checkAt at head
  unfold allAt at tail ⊢
  rw [rest] at tail
  cases h : rest b i with
  | nil => rfl
  | cons it xs =>
    rw [h] at head tail
    exact Bool.and_eq_true_iff.mpr ⟨head,tail⟩

theorem assemble {last b} (ok : metadata last b = true) (done : allAt last b 0 = true) :
    valid last b = true := Bool.and_eq_true_iff.mpr ⟨ok,done⟩

theorem both {p : Program} (a : valid false p.front = true) (b : valid true p.back = true) :
    approved p = true := Bool.and_eq_true_iff.mpr ⟨a,b⟩

end JsProof.Test262.SmTypedLocate
