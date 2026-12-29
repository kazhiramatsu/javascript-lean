import Test262TypedRelativeObserve
import Test262TypedSearchNaNRead

/-!
The iterator over a sparse source consumes an undefined value for a
missing position in an unmodified realm. The constructor argument is
normalized separately for each element kind before the method reads it.
All admitted representations of NaN have the same observed values.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRelative
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArrayIndex (Snapshot)
open ByteConversions (Column atIndex)
open KeyedTable.Read (take word text datum Reader)
open Assignments (ascii)
open TypedCallback (Parts)
open TypedCallback.Read (same)
open IteratorCells (Elements State Memory)
open ArrayAt (Argument Hook)
open TypedArrays.Relative (readAt CheckedAt)
open TypedColumn (normalize image Built ready)

open DataViews (Admits Encoding)
open TypedArrayResize (format)
open TypedArraySetup (Request)
open IteratorCells (literal)
open IteratorCells.Id (source arrayProto)
open TypedArrayBrands (Entry resolve)

def method : Entry := ⟨3,.prototype,"at",1,.validate⟩

theorem lookup (l : TypedArrayStates.Layout) (cap : TypedArrays.Capacity) :
    TypedRange.Lookup "at" method l cap := by
  have fixed : resolve .prototype "at" = some method := rfl
  exact ⟨(TypedArrayStates.inherited_method fixed l cap []).1,
    fun xs => (TypedArrayStates.inherited_method fixed l cap xs).2⟩

theorem named (e : Element) :
    ((bytes e.name).take 5 == bytes "Float") = (format e).floating := by
  cases e <;> rfl

def expand (items : Elements) := items.map (fun v => v.getD Datum.undef)

theorem source_read {items : Elements} (fit : items.length ≤ Arrays.maxLength)
    {i x} (hit : atIndex (expand items) i = some x) :
    (literal items).own (Assign.indexKey i) = some (.fresh (.primitive x)) ∨
    ((literal items).own (Assign.indexKey i) = none ∧ x = .undef) := by
  have shorter := TypedArrayIndex.in_range.mp ⟨_,hit⟩
  rw [expand,List.length_map] at shorter
  rw [Arrays.literal_slot (IteratorCells.literal_ok fit) i (Nat.lt_of_lt_of_le shorter fit)]
  clear fit shorter
  induction items generalizing i with
  | nil => cases hit
  | cons v xs ih =>
    cases i with
    | succ i => exact ih hit
    | zero =>
      cases v with
      | none => cases hit; exact .inr ⟨rfl,rfl⟩
      | some d => cases hit; exact .inl rfl

def Batch.raw (b : Batch) : Column := expand b.items

def select (floats integers : Column) (e : Element) :=
  if (format e).floating then floats else integers

def possible (b : Batch) (floats integers : Column) (e : Element) :=
  ready true b.raw e && decide (normalize e b.raw = some (select floats integers e))

def check (b : Batch) :=
  match normalize .float64 b.raw, normalize .int8 b.raw with
  | some floats,some integers =>
    decide (b.items.length ≤ 10) &&
    b.test floats true && b.test integers false &&
    (Family.numeric.elements true).all (possible b floats integers)
  | _,_ => false

variable {b : Batch} {half : Bool} {e : Element} {f : Factory} {flags : Features}

theorem decoded (ok : check b = true) (ctor : e ∈ Family.numeric.elements half) :
    b.items.length ≤ 10 ∧ ready true b.raw e = true ∧ ∃ xs,
    normalize e b.raw = some xs ∧ b.test xs (format e).floating = true := by
  unfold check at ok
  cases nums : normalize .float64 b.raw <;> rw [nums] at ok
  · cases ok
  cases ints : normalize .int8 b.raw <;> rw [ints] at ok
  · cases ok
  simp only [Bool.and_eq_true_iff,decide_eq_true_iff] at ok
  have all := (checked_all _ _).mp ok.2 e (TypedSearchNaN.member (only:=false) ctor)
  rw [possible,Bool.and_eq_true,decide_eq_true_eq] at all
  refine ⟨ok.1.1.1,all.1,_,all.2,?_⟩
  rw [select]
  cases (format e).floating with
  | true => exact ok.1.1.2
  | false => exact ok.1.2

structure Prepared (b : Batch) (e : Element) (f : Factory) : Prop where
  literalNode : b.start.node source = some (literal b.items)
  array : Arrays.literal (some arrayProto) (b.items.map fun v => v.map Objects.Value.primitive) =
    some (literal b.items)
  values : ∀ i x, atIndex b.raw i = some x →
    (literal b.items).own (Assign.indexKey i) = some (.fresh (.primitive x)) ∨
    ((literal b.items).own (Assign.indexKey i) = none ∧ x = .undef)
  floatName : ((bytes e.name).take 5 == bytes "Float") = (format e).floating
  method : TypedRange.Lookup "at" method ((Request.via b.raw.length).layout e f)
    (.live (b.raw.length*e.bytes))
  memory : ∀ le, ∃ xs log, Built true b.raw xs e f le log ∧
    (∃ pick, Admits pick log) ∧ ∀ pick : Encoding, Admits pick log →
      Execution b (image true b.raw e f le pick log) (format e).floating

theorem prepared (ok : check b = true) (ctor : e ∈ Family.numeric.elements half)
    (off : flags.immutable = false) (selected : f ∈ flags.factories) :
    Prepared b e f := by
  obtain ⟨bound,admitted,xs,decodes,calls⟩ := decoded ok ctor
  have fit := Nat.le_trans bound (show 10 ≤ Arrays.maxLength from by decide)
  obtain ⟨obj,literal,_⟩ := ArrayAt.created b.items b.hook fit
  refine ⟨obj,literal,fun _ _ => source_read fit,named e,lookup _ _,fun le => ?_⟩
  obtain ⟨log,init⟩ := TypedColumn.built admitted decodes (flags:=flags) (fun _ => off) selected le
  have small : xs.length ≤ 10 := by rw [init.normalized.length,Batch.raw,expand,List.length_map];exact bound
  refine ⟨xs,log,init,⟨_,init.admits⟩,fun pick allowed => ?_⟩
  have size := init.sizeOf pick
  exact executed (TypedRange.indexed size small (fun _ _ hit => init.read allowed hit)) size calls
end JsProof.Test262.TypedRelative
