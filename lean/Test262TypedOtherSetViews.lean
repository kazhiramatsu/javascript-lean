import Test262TypedOtherSetIndex
import Test262TypedColumn

/-!
Each view is freshly created from one or two primitive array elements.
Target and receiver use disjoint stores. Their local slot and buffer numbers
are interpreted within that store. A fresh typed receiver never aliases
the target, even when both use exactly the same constructor.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedOtherSet
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayIndex (Snapshot Valid Classified)
open Properties (Fields)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArrayStates (targetId target firstId secondId)
open TypedColumn (lane ready normalize Normalized Converts Built image)
open ByteConversions (Column atIndex)
open DataViews (Update History Encoding Admits replay)
open KeyedTable.Read (take word text datum Reader)
open JsProof.Test262.Assignments (ascii)
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1200000

def scalar (big : Bool) (i : Nat) : Datum :=
  if big then .big (.ofNat i) else .number (.ofNat i)

def twoPointThree : Number := (Decimal.ofParts false 23 (-1)).getD .nan
def unbox (big : Bool) : Datum := if big then .big 2 else .number twoPointThree

theorem literal : Decimal.ofParts false 23 (-1) = some twoPointThree := by decide +kernel

def span (twice : Bool) := if twice then 2 else 1
def items (x : Datum) (twice : Bool) : Column := if twice then [x,x] else [x]

structure Source (e : Element) (x y : Datum) (two : Bool) : Prop where
  allowed : ready true (items x two) e = true
  lane : TypedColumn.lane e x = some y

def Basis (e : Element) (big : Bool) : Prop :=
  (∀ b, Source e (scalar big 0) (scalar big 0) b) ∧
  (∀ b, Source e (scalar big 1) (scalar big 1) b) ∧
  ∃ d, Source e (unbox big) d false ∧ (big = true → d = .big 2)

def stable (e : Element) (x : Datum) : Bool :=
  ready true [x] e && ready true [x,x] e && decide (lane e x = some x)

def check (e : Element) (big : Bool) : Bool :=
  (stable e (scalar big 0) && stable e (scalar big 1)) &&
    (ready true [unbox big] e &&
      match lane e (unbox big) with
      | none => false
      | some d => decide (big = true → d = .big 2))

theorem stable_source {e : Element} {x : Datum} (ok : stable e x = true) (b : Bool) :
    Source e x x b := by
  obtain ⟨pair,retained⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨one,two⟩ := Bool.and_eq_true_iff.mp pair
  exact ⟨by cases b; exact one; exact two,of_decide_eq_true retained⟩

theorem basis {e : Element} {big : Bool} (ok : check e big = true) : Basis e big := by
  obtain ⟨pair,reviewed⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨zero,one⟩ := Bool.and_eq_true_iff.mp pair
  obtain ⟨made,returned⟩ := Bool.and_eq_true_iff.mp reviewed
  refine ⟨stable_source zero,stable_source one,?_⟩
  cases conv : lane e (unbox big) with
  | none => rw [conv] at returned;cases returned
  | some d =>
    rw [conv] at returned
    exact ⟨d,⟨made,conv⟩,of_decide_eq_true returned⟩

def Produced (e : Element) (le : Bool) (x y : Datum) (two : Bool) (a : Snapshot) :=
  ∃ log, Built true (items x two) (items y two) e .passthrough le log ∧
    a = image true (items x two) e .passthrough le Update.word log

variable {x y : Datum} {e : Element} {two le : Bool} {a : Snapshot}

theorem Source.start (src : Source e x y two) (le : Bool) :
    ∃ a, Produced e le x y two a := by
  have conv := TypedColumn.lane_iff.mp src.lane
  have all : Normalized e (items x two) (items y two) := by
    cases two
    · exact .cons conv .nil
    · exact .cons conv (.cons conv .nil)
  obtain ⟨log,built⟩ := TypedColumn.built (flags:=⟨false,false,false⟩)
    (f := .passthrough) src.allowed (TypedColumn.normalize_iff.mpr all) (fun _ => rfl)
      (.head _) le
  exact ⟨_,log,built,rfl⟩

theorem Produced.layout (done : Produced e le x y two a) :
    a.record.id = targetId ∧ a.record.view.element = e ∧ a.record.length = some (span two) := by
  obtain ⟨log,created,rfl⟩ := done
  exact ⟨rfl,rfl,by cases two <;> exact created.size⟩

theorem Produced.read (done : Produced e le x y two a) (i : Nat) (inside : i < span two) :
    a.value i = .primitive y := by
  obtain ⟨_,created,rfl⟩ := done
  apply created.read created.admits
  cases two with
  | false =>
    cases Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ inside)
    rfl
  | true =>
    cases i with
    | zero => rfl
    | succ i =>
      cases Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (Nat.lt_of_succ_lt_succ inside))
      rfl

theorem Produced.own (done : Produced e le x y two a) (k : Index) :
    a.descriptor k.number =
      if (k.hit (span two)).isSome then some (.fresh (.primitive y)) else none := by
  have length := done.layout.2.2
  rw [k.descriptor length]
  cases seen : k.hit (span two) with
  | none => rfl
  | some i =>
    obtain ⟨_,size,small⟩ := ((k.found length i).mpr seen).bound
    cases Option.some.inj (size.symm.trans length)
    rw [Option.map_some,done.read _ small]; rfl
end JsProof.Test262.TypedOtherSet
