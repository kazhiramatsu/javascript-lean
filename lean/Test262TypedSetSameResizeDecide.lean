import Test262TypedSetSameResizeSeed
import Test262TypedSetSameResizeRead
import Test262TypedSetSameResizeTransfer

/-!
Derive each new expected array independently from the writes and
physical resize action. Numeric and BigInt scripts have different
failure behavior. A failure before assigning the first replacement
leaves a fallback list of Number values in the BigInt script.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSetSameResize
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness View)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArrayIndex (Snapshot Filled exactCell)
open ByteConversions (Column atIndex)
open DataViews (Bytes zeros)
open TypedSetCopy (Pair Contents slots load)
open TypedArrays.Transfer (Runs Copied remote rawOps rawCopy)
open Resizable (Block Resize)
open ForOf.Resize (scalar)
open TypedArrayResize (format)
open TypedSpan (Indexed)

def family (diagnostic : Bool) := if diagnostic then Family.big else Family.numeric

def mixed : Column → Column → Bool
  | .big _::xs,.number _::ys => decide (xs.length = ys.length)
  | _,_ => false

def computed (p : Program) (e : Element) :=
  let z := scalar e 0
  p.initial.all (exact e) &&
    decide (fit z p.initial p.first.count = p.first.expected ∧
      fit z p.first.expected p.last.count = p.last.expected ∧
      fit z p.initial p.last.count = p.last.expected)

def verify (diagnostic : Bool) (p : Program) :=
  decide (p.family = family diagnostic ∧ p.initial.length = p.count ∧
    p.last.count < p.count ∧ p.count < p.first.count ∧
    p.first.count ≤ p.maximum ∧ p.maximum ≤ 10) &&
  (if diagnostic then mixed p.initial p.fallback else decide (p.initial = p.fallback)) &&
  (p.family.elements true).all (computed p)

structure Limits (p : Program) : Prop where
  count : p.initial.length = p.count
  smaller : p.last.count < p.count
  larger : p.count < p.first.count
  room : p.first.count ≤ p.maximum
  max : p.maximum ≤ 10

structure ValuesMatch (p : Program) (e : Element) : Prop where
  seed : p.initial.all (exact e) = true
  grown : fit (scalar e 0) p.initial p.first.count = p.first.expected
  clipped : fit (scalar e 0) p.first.expected p.last.count = p.last.expected
  short : fit (scalar e 0) p.initial p.last.count = p.last.expected

variable {diagnostic : Bool} {p : Program} {e : Element} {le : Bool}
    {b c : Block} {xs ys : Column}

theorem Limits.roomAll (limits : Limits p) : p.initial.length ≤ p.maximum := by
  rw [limits.count]
  exact Nat.le_trans (Nat.le_of_lt limits.larger) limits.room

theorem Limits.small (limits : Limits p) : p.initial.length ≤ 10 :=
  Nat.le_trans limits.roomAll limits.max

theorem Limits.last (limits : Limits p) : p.last.count ≤ p.maximum :=
  Nat.le_trans (Nat.le_of_lt (Nat.lt_trans limits.smaller limits.larger)) limits.room

theorem checked {half : Bool} (ok : verify diagnostic p = true)
    (active : e ∈ p.family.elements half) :
    p.family = family diagnostic ∧ Limits p ∧ ValuesMatch p e ∧
      (diagnostic = true → mixed p.initial p.fallback = true) ∧
      (diagnostic = false → p.initial = p.fallback) := by
  rw [verify,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,Values.checked_all] at ok
  obtain ⟨⟨⟨form,n,low,high,room,bound⟩,off⟩,all⟩ := ok
  have inside := ((Family.admitted _ _ _).mp active).1
  have good := all e ((Family.admitted _ _ _).mpr ⟨inside,.inl rfl⟩)
  rw [computed,Bool.and_eq_true,decide_eq_true_eq] at good
  exact ⟨form,⟨n,low,high,room,bound⟩,⟨good.1,good.2.1,good.2.2.1,good.2.2.2⟩,
    fun h => by subst diagnostic;exact off,fun h => by subst diagnostic;exact of_decide_eq_true off⟩

def Matches (e : Element) (le : Bool) (b : Block) (xs : Column) :=
  (target e b).length = some xs.length ∧ Indexed (target e b) le b.data xs

structure FirstFailure (e : Element) (le : Bool) (b : Block) (ys : Column) : Prop where
  size : (target e b).length = some ys.length
  atZero : ∃ (z : Int) (n : Number),
    atIndex ys 0 = some (.number n) ∧ Datum.big z ≠ .number n ∧
      ∀ (S : Type) (call : Calls S) (h : Heap S) (fuel : Nat),
        TypedArrayIndex.fetch call ⟨target e b,le,b.data⟩ h (Assign.indexKey 0)
          (.object (target e b).id) fuel = some (.normal (.primitive (.big z)),h)
  unequal : ¬ Matches e le b ys

theorem mismatch (bad : mixed xs ys = true) (same : Matches e le b xs) :
    FirstFailure e le b ys := by
  unfold mixed at bad
  split at bad
  next z as n bs =>
    have len : as.length = bs.length := of_decide_eq_true bad
    have first := same.2 0 (.big z) rfl
    refine ⟨?_,⟨z,n,rfl,(fun h => by cases h),first⟩,?_⟩
    · rw [same.1,List.length_cons,List.length_cons,len]
    · intro equal
      let h : Heap Unit := ⟨[],()⟩
      let fn : Calls Unit := fun _ _ _ heap => (.typeError,heap)
      have x := first Unit fn h 0
      rw [equal.2 0 (.number n) rfl Unit fn h 0] at x
      cases x
  next => cases bad
end JsProof.Test262.TypedSetSameResize
