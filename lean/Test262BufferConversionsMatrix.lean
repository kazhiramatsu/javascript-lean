import Test262BufferConversionsArguments
import ObjectArrayEdit
import Test262BufferCopyPaint

/-!
Check a Cartesian family of start/end arguments without expanding its square in the kernel. Each invocation orders all callbacks and preserves the source. Each destination byte agrees with the dense Array.prototype.slice reference.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.BufferConversions
open JsProof.Values JsProof.Objects JsProof.Objects.Buffers
open JsProof.Objects.Buffers.Lock

/-- The Script uses the signed table values in conditional expressions,
then takes Math.max(0,end - start). Only integers between -32 and 32
occur before subtraction. Each arithmetic operation is exact in binary64. -/
def branch (x : Int) : Int := if 0 ≤ x then x else 32+x

def expected (left right : Row) := (branch right.expected - branch left.expected).toNat

theorem branch_ok {i : Int} (small : -32 ≤ i) : branch i = Int.ofNat (offset i) := by
  cases i with
  | ofNat k =>
    have nonnegative : 0 ≤ Int.ofNat k := Int.natCast_nonneg k
    rw [branch,offset,ite_eq_left nonnegative,ite_eq_left nonnegative]
    rfl
  | negSucc k =>
    have neg : ¬ 0 ≤ Int.negSucc k := by intro h; cases h
    rw [branch,offset,ite_eq_right neg,ite_eq_right neg]
    change (32:Int) + -↑(k+1) = ↑((32:Nat) - (k+1))
    change -(32 : Int) ≤ -↑(k+1) at small
    rw [Int.add_neg_eq_sub,← Int.toNat_sub]
    exact (Int.toNat_of_nonneg (Int.sub_nonneg.mpr (Int.le_of_neg_le_neg small))).symm

theorem count_exact (left : ResolvedBy .slice r a) (right : ResolvedBy .slice u z) :
    expected r u = offset u.expected - offset r.expected := by
  rw [expected,branch_ok left.clamps.1,branch_ok right.clamps.1]
  exact Int.toNat_sub _ _

def portion (a z : Row) : Slice.Window := ⟨offset a.expected,expected a z⟩

theorem bounds_exact (left : ResolvedBy .slice r a) (right : ResolvedBy .slice u z) :
    Window.bounds 32 (some a.value) (some z.value) = ⟨offset r.expected,offset u.expected⟩ := by
  change Window.Bounds.mk (ArrayEdit.relative 32 (ArraySearch.truncate a.value))
    (ArrayEdit.relative 32 (ArraySearch.truncate z.value)) = _
  rw [left.clamps.2.2,right.clamps.2.2]

/-- The dense Array.from result contains the source Uint8Array elements.
The raw arguments have already been converted to Number. Neither end is
undefined. Select the actual Array.prototype.slice edit plan. -/
def reference (a z : Resolved) : ArrayEdit.Plan :=
  let request : ArrayEdit.Request := ⟨.slice,.object 4,
    [.primitive (.number a.value),.primitive (.number z.value)]⟩
  request.plan 4 5 32 (ArraySearch.truncate a.value) (ArraySearch.truncate z.value)

theorem reference_exact (left : ResolvedBy .slice r a) (right : ResolvedBy .slice u z) :
    reference a z = ⟨.slice,4,5,32,offset r.expected,expected r u,[]⟩ := by
  change ArrayEdit.Plan.mk .slice 4 5 32
    (ArrayEdit.relative 32 (ArraySearch.truncate a.value))
    (ArrayEdit.relative 32 (ArraySearch.truncate z.value) -
      ArrayEdit.relative 32 (ArraySearch.truncate a.value)) [] = _
  rw [left.clamps.2.2,right.clamps.2.2,count_exact left right]

theorem reference_schedule (left : ResolvedBy .slice r a) (right : ResolvedBy .slice u z) :
    (reference a z).script =
      (List.range (expected r u)).map (fun i => ArrayEdit.Action.copy 4 5
        (offset r.expected + i) i) ++ [.resize 5 (expected r u)] := by
  rw [ArrayEdit.slice_schedule _ rfl,reference_exact left right]
  rfl

theorem sliced (left : ResolvedBy .slice r a) (right : ResolvedBy .slice u z)
    (xok : Uses a x f) (yok : Uses z y g) (s : Trace) :
    Window.slice (Lock.receiver 32 none) (x.hook .start) (y.hook .stop) s =
      some (.ok (portion r u),Lock.receiver 32 none,g.after .stop (f.after .start s)) := by
  refine Window.slice_iff.mpr (.normal (.bounds rfl) (left.read_bound xok _ _ _)
    (right.read_bound yok _ _ _) ?_)
  rw [bounds_exact left right,portion,count_exact left right]
  exact .ready right.bound

theorem same_contents (left : ResolvedBy .slice r a) (right : ResolvedBy .slice u z)
    (h : DataViews.Bytes) (le : Bool) {i} (valid : i < expected r u) :
    offset r.expected + i < 32 ∧
    Move.peek 2 (Slice.copy 0 2 (portion r u).first (portion r u).count h) le i =
      Move.peek 0 h le ((reference a z).start+i) := by
  have copy := Slice.copied (by decide : 0 ≠ 2) (portion r u).first (portion r u).count h
  constructor
  · rw [count_exact left right] at valid
    have step : Window.Finished ⟨offset r.expected,offset u.expected⟩ (Lock.receiver 32 none)
        (.ok ⟨offset r.expected,offset u.expected - offset r.expected⟩) := .ready right.bound
    exact step.available (i := i) valid
  · rw [Move.peek,Move.peek,Move.lane_read,Move.lane_read,copy.exact i valid,
      reference_exact left right]
    rfl

end JsProof.Test262.BufferConversions
