import Test262TypedRABZeroRead
import Test262TypedRABZeroDelivery
import Test262TypedRABFillOnePlan
import Test262TypedRABCallbackTarget

/-!
A reset of the original block, ordinary validation and all fill writes
precede the coercion hook. Even a nonzero source fill cannot affect the
computed result after the source is resized to zero.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRABZero
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedSpecies (Memory resultId outputBuffer selection)
open TypedSpeciesDefault (fresh fresh_length)
open TypedArrayFamily (Family)
open TypedArrays.Species (big)
open DataViews (Bytes zeros)
open Resizable (Block Resize resized)
open TypedArrays.Window (Span Transfer Invoked)
open TypedArrayResize (format)
open TypedSpecies (sourceBuffer)
open TypedRABFill (tracking operations)
open IteratorSearch (start)
open TypedArrayIndex (Filled Snapshot)
open ForOf.Resize (scalar)

abbrev Numeric (e : Element) := big e = false ∧ (format e).big = false
theorem numeric {e : Element} {enabled} (mem : e ∈ Family.numeric.elements enabled) :
    Numeric e := by
  have hit := ((Family.admitted ..).mp mem).1
  cases e <;> first | exact ⟨rfl,rfl⟩ | cases hit

def layout (e : Element) : TypedArrayStates.Layout := ⟨e,0,none⟩

def input (e : Element) (n : Nat) : TypedArrays.Region.Input Unit :=
  ⟨e,sourceBuffer,false,fun h => (.ok 0,h),none,fun _ => .live (n*e.bytes)⟩

theorem made (e : Element) (n : Nat) :
    TypedArrays.Region.Constructed (input e n) 0 () (.ok (source e n),()) :=
  .aligned rfl (Nat.zero_mod e.bytes)
    (.omitted rfl (.success rfl (.auto rfl (Nat.zero_le _))))

def Getter (e : Element) (n : Nat) :=
  TypedGetter.Returned (layout e) (.live (n*e.bytes)) .buffer
    (.object TypedArrayStates.bufferId)

theorem getter (e : Element) (n : Nat) : Getter e n := by
  have fits : (layout e).view.Fits (n*e.bytes) := ⟨Nat.zero_le _,Nat.le_refl _⟩
  apply TypedGetter.read_live (count:=n) fits
  rw [TypedArrayStates.Layout.record,TypedArrays.live_length fits]
  change some ((n*e.bytes)/e.bytes) = some n
  rw [Nat.mul_div_cancel _ e.positive]

def values (n x : Nat) : List Datum := List.replicate n (.number (.ofNat x))
def fillOps (n : Nat) := operations tracking n ⟨n,.ofNat 0⟩ false

def Fill (e : Element) (le : Bool) (n x : Nat) (b : Block) (data : Bytes) :=
  TypedRange.Lookup "fill" TypedRange.filler (layout e) (.live (n*e.bytes)) ∧
  TypedArrays.Ranges.Runs (fillOps n) start (.fill (num x) .undef .undef)
    (.normal (.fill (.number (.ofNat x)) 0 n),start) ∧
  Filled (source e n) le 0 (values n x) b.data data ∧
  TypedSpan.Indexed (source e n) le data (values n x)

theorem filled {e : Element} (kind : Numeric e) {x n : Nat} (tiny : x ≤ 10)
    (small : n ≤ 10) (le : Bool) (b : Block) : ∃ data, Fill e le n x b data := by
  have ok : TypedArrayIndex.exactCell e (.number (.ofNat x)) = true := by
    have convert := TypedRABCallback.codec e (i:=x) (Nat.lt_succ_of_le tiny)
    rw [kind.2] at convert
    exact convert
  have ready : (values n x).all (TypedArrayIndex.exactCell (source e n).view.element) = true := by
    change (List.replicate n _).all (TypedArrayIndex.exactCell e) = true
    clear small
    induction n with
    | zero => rfl
    | succ i ih => rw [List.replicate_succ,List.all_cons,ok,ih];rfl
  obtain ⟨data,writes⟩ := TypedArrayIndex.fill ready le 0 b.data
  refine ⟨data,TypedRange.fill_lookup _ _,?_,writes,?_⟩
  · have valid : (fillOps n).check start = some n := TypedRABFillOne.measured _
    have result := TypedRABFillOne.absent (x:=num x)
      (d:=.number (.ofNat x)) (t:=start) valid rfl rfl valid
    rw [Nat.min_self] at result
    exact result
  · apply TypedSpan.indexed
    · rw [values,List.length_replicate,length]
    · rw [values,List.length_replicate]
      exact small
    · intro i y here
      have seen := writes.read here
      rw [Nat.zero_add] at seen
      exact seen

def initial (e : Element) (n : Nat) : Block :=
  ⟨n*e.bytes,n*e.bytes,zeros⟩

def reset (e : Element) (n : Nat) (b : Block) := resized sourceBuffer b (n*e.bytes)
def finish (e : Element) (n : Nat) (b : Block) (mem : Bytes) :=
  resized sourceBuffer {reset e n b with data:=mem} 0

structure Written (e : Element) (n x : Nat) (le : Bool) (b t : Block) : Prop where
  restore : Resize sourceBuffer b (n*e.bytes) true (true,reset e n b)
  witness : (reset e n b).size = n*e.bytes
  callback : Getter e n
  writes : ∃ data, Fill e le n x (reset e n b) data ∧
    Resize sourceBuffer {reset e n b with data:=data} 0 true (true,t)
  size : t.size = 0
  capacity : t.maximum = n*e.bytes

theorem written {e : Element} (kind : Numeric e) {x n : Nat} (tiny : x ≤ 10)
    (small : n ≤ 10) (le : Bool) {b : Block} (fits : b.maximum = n*e.bytes) :
    ∃ t, Written e n x le b t := by
  obtain ⟨data,filled⟩ := filled kind tiny small le (reset e n b)
  exact ⟨finish e n b data,.transferred (Nat.le_of_eq fits.symm),rfl,getter _ _,
    ⟨data,filled,.transferred (Nat.zero_le _)⟩,rfl,fits⟩
end JsProof.Test262.TypedRABZero
