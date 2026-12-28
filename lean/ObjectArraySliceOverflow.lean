import ObjectArrayEdit
import ObjectArrayLength

/-!
ECMA-262 (2025) §§23.1.3.28 and 10.4.2.3. A length can be a valid
LengthOfArrayLike and still exceed the capacity of ArrayCreate. Keep
all heaps produced by reads, conversions and allocation. No input list
or array of the requested length is needed.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Objects.ArrayEdit.Slice
open Values

open ArrayCallback (indexValue)

def request (i start stop : Nat) : Request := ⟨.slice,.object i,[indexValue start,indexValue stop]⟩

def width (n start stop : Nat) := min n stop - min n start

theorem size (n i start stop : Nat) :
    (request i start stop).count n (relative n (.natural start)) (.natural stop) =
      width n start stop := rfl

variable {S : Type} {ops : Ops S} {h t u v w : Heap S} {i n start stop : Nat} {error : Value}

theorem allocation_throws
    (length : n ≤ ArraySearch.limit)
    (failed : ops.allocate h i (width n start stop) = some (.throwValue error,t)) :
    allocate ops h (request i start stop) i n (.natural start) (.natural stop) =
      some (.throwValue error,t) := by
  have small : n-width n start stop ≤ ArraySearch.limit :=
    Nat.le_trans (Nat.sub_le ..) length
  unfold allocate
  dsimp only
  rw [size]
  change (if n-width n start stop > ArraySearch.limit then _ else _) = _
  rw [ite_eq_right (Nat.not_lt.mpr small),failed]
  rfl

theorem overflowing
    (length : n ≤ ArraySearch.limit)
    (measureDone : measure ops h i = some (.normal (.natural n),t))
    (first : ops.base.convert t (indexValue start) = some (.normal (.natural start),u))
    (second : ops.base.convert u (indexValue stop) = some (.normal (.natural stop),v))
    (tooWide : Arrays.maxLength < width n start stop)
    (failed : ∀ k, Arrays.maxLength < k → ops.allocate v i k = some (.throwValue error,w)) :
    ArrayUpdate.Executes ops h
      ⟨.cut .slice,.object i,[indexValue start,indexValue stop]⟩ (.throwValue error,w) 0 := by
  have rest : remaining ops u (request i start stop) = some (.normal (.natural stop),v) := second
  have raw : prepare ops h (request i start stop) = some (.throwValue error,w) := by
    rw [captured (r:=request i start stop) (i:=i) (t:=h) rfl measureDone first rest]
    change allocate ops v _ i (min n ArraySearch.limit) _ _ = _
    rw [Nat.min_eq_left length]
    exact allocation_throws length (failed _ tooWide)
  apply ArrayUpdate.Executes.thrown
  change (prepare ops h (request i start stop)).map (Outcome.map ArrayUpdate.Plan.cut) = _
  rw [raw]
  rfl

theorem no_copy
    (length : n ≤ ArraySearch.limit)
    (measureDone : measure ops h i = some (.normal (.natural n),t))
    (first : ops.base.convert t (indexValue start) = some (.normal (.natural start),u))
    (second : ops.base.convert u (indexValue stop) = some (.normal (.natural stop),v))
    (tooWide : Arrays.maxLength < width n start stop)
    (failed : ∀ k, Arrays.maxLength < k → ops.allocate v i k = some (.throwValue error,w))
    (budget : Nat) :
    ArrayUpdate.invoke ops h
      ⟨.cut .slice,.object i,[indexValue start,indexValue stop]⟩ budget =
      some (.throwValue error,w) :=
  ArrayUpdate.invoke_iff.mpr
    ⟨0,overflowing length measureDone first second tooWide failed,Nat.zero_le _⟩

end JsProof.Objects.ArrayEdit.Slice
