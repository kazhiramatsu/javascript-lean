import Test262TypedJoinDetachChange
import Test262IteratorResizeView

/-!
A fresh unshared resizable block. Keep the original length in the caller
and recompute valid indices in the resized view. Allocation succeeds,
with no assumption on byte order or the number versus BigInt element kind.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedJoinGrowth
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness View)
open TypedArrayFamily (Family Factory Features)
open TypedArraySetup (factories tracks)
open TypedArrayStates (Layout bufferId targetId)
open ByteConversions (Column atIndex)
open DataViews (Bytes)
open TypedArrayIndex (Snapshot)
open KeyedTable.Read (take word text datum Reader)
open Assignments (ascii)
open TypedCallback (Parts)
open TypedCallback.Read (binding raises simple same finish nat increment)
open TypedSpecies (Input original)
open TypedWindow (Roster roster)
open TypedArrays.Join (Joined)
open ArrayJoin (Plan Visits)
open TypedRange (Indexed Sequence sequence)
open TypedArraySetup (Detached)
open TypedJoin (ReadFrom fold)
open TypedRange (Lookup)
open IteratorResize (Region)
open Resizable (Block)
open ForOf.Resize (scalar load)
open TypedArrayResize (format)

structure Shape where
  size : Nat
  maximum : Nat
  target : Nat
  fixed : Bool
  deriving Repr, Lean.ToExpr

def Shape.region (s : Shape) : Region := ⟨0,if s.fixed then some s.size else none⟩

def Shape.block (s : Shape) (e : Element) : Block :=
  ⟨s.size*e.bytes,s.maximum*e.bytes,DataViews.zeros⟩

def Shape.before (s : Shape) (e : Element) : Witness := s.region.record e (s.block e)

def Shape.post (s : Shape) (e : Element) (le : Bool) (b : Block) : Snapshot :=
  ⟨s.region.record e b,le,b.data⟩

def Shape.well (s : Shape) := s.size ≤ s.maximum ∧ s.target ≤ s.maximum ∧ s.size ≤ 10

instance (s : Shape) : Decidable (s.well) := by unfold Shape.well;infer_instance

theorem measurable {n : Nat} {b : Block} {e : Element}
    (r : Region) (size : b.size = n*e.bytes) : (r.record e b).length = r.length n := by
  by_cases fits : r.endPos ≤ n
  · rw [Region.length,ite_eq_left fits,Region.record,size,
      TypedArrays.live_length ((IteratorResize.fits r e n).mpr fits)]
    change some (r.count.getD ((n*e.bytes - r.offset*e.bytes) / e.bytes)) = _
    rw [← Nat.sub_mul,Nat.mul_div_cancel _ e.positive]
  · have bad : (r.record e b).outOfBounds = true := by
      cases eq : (r.record e b).outOfBounds with
      | false =>
        rw [Region.record,size,TypedArrays.live_iff,IteratorResize.fits] at eq
        exact False.elim (fits eq)
      | true => rfl
    rw [Region.length,ite_eq_right fits,(TypedArrays.out_of_bounds bad).1]

theorem original (s : Shape) (e : Element) :
    (s.before e).length = some s.size := by
  rw [Shape.before,measurable (n:=s.size) _ rfl]
  cases s with
  | mk n m k fix =>
    cases fix
    · exact congrArg some (Nat.sub_zero _)
    · change (if 0+n ≤ n then some n else none) = _
      rw [Nat.zero_add,ite_eq_left (Nat.le_refl _)]

theorem writes {s : Shape} (ok : s.well) (e : Element) :
    ∃ b, Resizable.Resize 0 (s.block e) (s.target*e.bytes) true (true,b) :=
  ⟨_,Resizable.Resize.transferred (id:=0) (b:=s.block e)
    (Nat.mul_le_mul_right e.bytes ok.2.1)⟩

theorem viewed {s : Shape} {e : Element} {le : Bool} {b : Block} {i : Nat}
    (step : Resizable.Resize 0 (s.block e) (s.target*e.bytes) true (true,b))
    (room : i < s.target) :
    (s.post e le b).value i = .primitive (scalar e 0) := by
  have eq : (s.post e le b).value i = load e le i b := by
    unfold TypedArrayIndex.Snapshot.value TypedArrayIndex.Snapshot.span
    change (format e).decode ((DataViews.Span.mk 0 (0*e.bytes+i*e.bytes) e.bytes le).read b.data)
      = load e le i b
    rw [Nat.zero_mul,Nat.zero_add]
    rfl
  rw [eq]
  have fit := Nat.mul_le_mul_right e.bytes (show i+1 ≤ s.target from room)
  by_cases inside : i < s.size
  · rw [ForOf.Resize.sameBytes (Nat.mul_le_mul_right e.bytes inside) fit step]
    change (format e).decode (DataViews.pack (DataViews.zeros 0) le (i*e.bytes) e.bytes) = _
    rw [DataViews.pack_zero (bytes:=DataViews.zeros) (fun _ => rfl),ForOf.Resize.zero]
  · exact ForOf.Resize.grownBytes (Nat.mul_le_mul_right _ (Nat.le_of_not_lt inside)) fit step

def cell (big : Bool) (live i : Nat) : Datum :=
  if i < live then (if big then .big 0 else .number (.ofNat 0)) else .undef

def cells (big : Bool) (live : Nat) : Nat → Nat → Column
  | _,0 => []
  | i,n+1 => cell big live i :: cells big live (i+1) n

def Shape.column (s : Shape) (big : Bool) :=
  cells big ((s.region.length s.target).getD 0) 0 s.size

theorem count (big : Bool) (live i n : Nat) : (cells big live i n).length = n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => rw [cells,List.length_cons,ih]

theorem atCell {big : Bool} {live i n j : Nat} {x : Datum}
    (hit : atIndex (cells big live i n) j = some x) :
    x = cell big live (i+j) := by
  induction n generalizing i j with
  | zero => cases hit
  | succ n ih =>
    cases j with
    | zero => exact (Option.some.inj hit).symm
    | succ j =>
      have found := ih (i:=i+1) (j:=j) hit
      rw [Nat.add_assoc,Nat.add_comm 1] at found
      exact found

theorem absent {a : Snapshot} {i : Nat} (small : i < 10)
    (limit : ¬ i < a.record.length.getD 0) : a.descriptor (.ofNat i) = none := by
  refine TypedArrayIndex.absent_iff.mpr (fun j valid => ?_)
  obtain ⟨k,eq,hit⟩ := valid.bound
  have proof := of_decide_eq_true (TypedSearch.checked i small)
  have exactI : ByteConversions.integer (.number (.ofNat i)) = some (.ofNat i) := proof.2.1
  have found := Option.some.inj (exactI.symm.trans (ByteConversions.integer_iff.mpr valid.exact))
  cases found
  rw [eq] at limit
  exact limit hit

theorem indexed {s : Shape} {e : Element} {le : Bool} {b : Block}
    (ok : s.well) (step : Resizable.Resize 0 (s.block e) (s.target*e.bytes) true (true,b)) :
    Indexed (s.post e le b).record le b.data (s.column (format e).big) := by
  intro i x hit S fn h fuel
  have bound := TypedArrayIndex.in_range.mp ⟨_,hit⟩
  rw [Shape.column,count] at bound
  have small := Nat.lt_of_lt_of_le bound ok.2.2
  have key := TypedSearch.key_proof small
  let a := s.post e le b
  have size : a.record.length = s.region.length s.target :=
    measurable s.region step.copied.2.2.1
  have found := atCell hit
  rw [Nat.zero_add,cell,← size] at found
  by_cases live : i < a.record.length.getD 0
  · rw [ite_eq_left live] at found
    cases measured : a.record.length with
    | none =>
      rw [measured] at live
      exact False.elim (Nat.not_lt_zero _ live)
    | some n =>
      rw [measured] at live
      have good := key.valid a.record n measured live
      have value := (TypedArrayIndex.present (a:=a) key.canonical good h fuel).2.2 fn
        (.object a.record.id)
      have room := IteratorResize.room (size.symm.trans measured)
      have fresh := viewed (le:=le) step (Nat.lt_of_lt_of_le (show i < n from live)
        (Nat.le_trans (Nat.le_add_left _ _) room))
      rw [show a.value i = _ from fresh] at value
      rw [found];exact value
  · rw [ite_eq_right live] at found
    rw [found]
    exact (TypedArrayIndex.missing (a:=a) key.canonical (absent (a:=a) small live) h fuel).2.2 _ _
end JsProof.Test262.TypedJoinGrowth
