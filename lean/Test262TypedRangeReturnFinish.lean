import Test262TypedRangeReturnCoerce

/-!
Identity results are paired with actual storage transitions.
For full fills the same scalar is written in increasing index order.
The postfix case also observes two values through typed indexed Get.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRangeReturn
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArraySetup (factories)
open TypedArrayStates (Layout targetId target bufferId)
open ByteConversions (Column atIndex)
open DataViews (Bytes)
open TypedArrayIndex (Snapshot exactCell)
open TypedArrayResize (format)
open KeyedTable.Read (take word text datum Reader)
open Assignments (ascii)
open TypedCallback (Parts)
open TypedCallback.Read (binding raises simple same finish nat increment)
open TypedArrays.Ranges (Request Plan Ops Runs prepare live original)
open TypedSetGate (isBig)
open ArrayRange (Copy)

open TypedRange (operations Lookup method filler copy_lookup fill_lookup Roster roster)
open TypedArraySetup (tracks plan perform maximum selected_mutable Detached)
open TypedArrays (Capacity validate)

open TypedCallbackLength (Shadow Installation installation)
open TypedColumn (Writes Normalized)
open TypedRange (bounded)
open TypedRangeDetach (Prepared ready active)
open DataViews (History Admits replay)

open TypedArrays.Ranges (Changed copy copy_placed)
open TypedColumn (normalize lane)
open TypedRangeFill (initial stored)

def matchesOutput (k : Family) (len : Nat) (observe : Observation) : Plan → Bool
  | .copyWithin _ size =>
    match observe with
    | .sameObject => decide (size = len)
    | _ => false
  | .fill x i j =>
    bounded k x 11 && decide (i = 0 ∧ j = len) &&
      match observe with
      | .sameObject => true
      | .incremented _ _ a b => decide (len = 2 ∧ x = a ∧ x = b)

def agrees (k : Family) (r : Row) : Option (Outcome State Plan) → Bool
  | some (.normal plan,t) => decide (t.extra = r.expect.after) &&
      matchesOutput k r.data.size r.expect plan
  | _ => false

def Row.check (r : Row) (k : Family) :=
  decide (k ≠ .all ∧ r.data.size ≤ 65536) && r.data.check k && r.expect.check k &&
  agrees k r (prepare (machine k (some r.data.size)) (start r.expect.before) r.request)

def events (w : Witness) (le : Bool) (x : Datum) (n : Nat) (prior log : History) :=
  Writes w le 0 (List.replicate n x) (List.replicate n x) prior log

inductive Returned (w : Witness) (le : Bool) (before : History) :
    Plan → V → Bytes → Prop where
  | copied : Admits pick before → Changed w.view c (replay pick before) (live c len) mem →
    Returned w le before (.copyWithin c len) (.object w.id) mem
  | filled : events w le x len before log → Admits pick log →
    Returned w le before (.fill x 0 len) (.object w.id) (replay pick log)

def Seen (w : Witness) (le : Bool) (mem : Bytes) (i : Nat) (v : Datum) :=
  ∀ (S : Type) (fn : Calls S) (h : Heap S) (fuel : Nat),
    TypedArrayIndex.fetch fn ⟨w,le,mem⟩ h (Assign.indexKey i) (.object w.id) fuel =
      some (.normal (.primitive v),h)

def Readback (w : Witness) (le : Bool) (mem : Bytes) : Observation → Prop
  | .sameObject => True
  | .incremented _ _ a b => Seen w le mem 0 a ∧ Seen w le mem 1 b

variable {k : Family} {s : Source} {e : Element} {f : Factory} {half : Bool} {x : Datum}
  {w : Witness} {le : Bool} {n : Nat} {before log : History} {pick : DataViews.Encoding}

theorem repeat_normal (cast : lane e x = some x) (n : Nat) :
    Normalized e (List.replicate n x) (List.replicate n x) := by
  induction n with
  | zero => exact .nil
  | succ n ih =>
    rw [List.replicate_succ]
    exact .cons (TypedColumn.lane_iff.mp cast) ih

theorem known (single : k ≠ .all) (seen : e ∈ k.elements half) (ok : s.check k = true) :
    Normalized e (s.values k) (s.values k) := by
  cases s with
  | direct => exact .nil
  | array xs => exact TypedColumn.normalize_iff.mp (initial single seen ok)
  | count n =>
    have digit : bounded k (TypedRange.literal k 0) 11 = true := by
      cases k <;> kernel_rfl
    exact repeat_normal (stored single seen digit) n

theorem seen_pair (pair : w.length = some 2) (wrote : events w le x 2 before log)
    (admitted : Admits pick log) :
    Seen w le (replay pick log) 0 x ∧ Seen w le (replay pick log) 1 x := by
  have result : TypedRange.Indexed w le (replay pick log) [x,x] := by
    apply TypedRange.indexed (ys:=[x,x]) pair (show 2 ≤ 10 from by decide)
    intro i v hit
    have read := TypedColumn.Writes.read wrote admitted (j:=i) (v:=v) hit
    rw [Nat.zero_add] at read
    exact read
  exact ⟨result 0 _ rfl,result 1 _ rfl⟩

theorem finish {plan : Plan} {test : Observation} (single : k ≠ .all) (seen : e ∈ k.elements half)
    (kind : w.view.element = e) (size : w.length = some n)
    (valid : ∀ u ∈ before, DataViews.Update.Valid u)
    (ok : matchesOutput k n test plan = true) (le : Bool) :
    ∃ mem, Returned w le before plan (.object w.id) mem ∧ Readback w le mem test := by
  cases plan with
  | copyWithin c len =>
    cases test with
    | incremented => cases ok
    | sameObject =>
      exact ⟨_,.copied (DataViews.canonical valid) (copy_placed w.view c len _),trivial⟩
  | fill d i j =>
    obtain ⟨checks,observation⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨permitted,range⟩ := Bool.and_eq_true_iff.mp checks
    obtain ⟨rfl,rfl⟩ := of_decide_eq_true range
    have cast := stored single seen permitted
    rw [← kind] at cast
    obtain ⟨log,written⟩ := (repeat_normal cast j).written (w:=w) le 0 before
    have adm := DataViews.canonical (written.valid valid)
    refine ⟨_,.filled written adm,?_⟩
    cases test with
    | sameObject => trivial
    | incremented old value a b =>
      obtain ⟨rfl,rfl,rfl⟩ := of_decide_eq_true observation
      exact seen_pair size written adm
end JsProof.Test262.TypedRangeReturn
