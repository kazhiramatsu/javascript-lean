import ObjectStringEntries
import Test262TypedSetStoreReceiver

/-!
ToObject for the array-like branch of TypedArray.prototype.set.
The projection of each unmodified prototype keeps exactly the keys
a length or indexed Get can inspect. The new wrapper has its own
object identity and its primitive value is recorded separately.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSetPrimitive
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArraySetup (factories)
open TypedArrayStates (Layout targetId target bufferId)
open TypedArrayIndex (Sample Prepared)
open ByteConversions (Column atIndex)
open KeyedTable.Read (take word text datum Reader)
open Assignments (ascii)
open TypedCallback (Parts)
open TypedCallback.Read (binding raises simple same finish nat increment)
open TypedArrays.Transfer (Context End Ops Runs Status Info Phase)
open TypedArrays.Species (number)
open Assign (lengthKey indexKey)

open TypedSetGate (Origin Claim Call sample secondary layout isBig Lookup lookup)
open TypedArraySetup (Request Detached)
open TypedArrays.Transfer (branded inspect inspect_iff)
open TypedArrays (Capacity Slots Observe)
open TypedSetStore (Edit Edits image Hooks Concrete Representative)
open TypedStaticStore (record)
open TypedSetGate (isBig)
open TypedSetGate.Read (create literal endOf)

structure Trace where
  boxed : Option (ObjectId × V) := none
  syntaxError : Option ObjectId := none

abbrev State := TypedSetStore.State Trace
abbrev Memory := Heap State

def prototype : V → Option ObjectId
  | .primitive (.text _) => some 1
  | .primitive (.number _) => some 2
  | .primitive (.flag _) => some 3
  | .primitive (.big _) => some 4
  | .symbol _ => some 5
  | _ => none

def parent : Object := {prototype:=some 0}
def initial : Memory := ⟨[{},parent,parent,parent,parent,parent,parent],{data:={}}⟩

def remember (s : State) (id : ObjectId) (x : V) :=
  {s with data:={s.data with boxed:=some (id,x)}}

def toObject (h : Memory) (x : V) : Option (Outcome State ObjectId) :=
  match x with
  | .primitive .null | .primitive .undef => some (.typeError,h)
  | .object i => some (.normal i,h)
  | _ => Assign.freshBox prototype remember h x

theorem nullish (h : Memory) :
    toObject h (.primitive .null) = some (.typeError,h) ∧
    toObject h .undef = some (.typeError,h) := ⟨rfl,rfl⟩

structure Boxed (h : Memory) (v : V) (i : ObjectId) (t : Memory) (o : Object) : Prop where
  fresh : h.node i = none
  node : t.node i = some o
  wrapped : Assign.wrapper prototype v = some o
  saved : t.extra = remember h.extra i v
  frame : ∀ j old, h.node j = some old → t.node j = some old

variable {h t : Memory} {i : ObjectId} {v : V} {o : Object} {s : Text}

theorem boxed (live : prototype v ≠ none) (step : toObject h v = some (.normal i,t)) :
    ∃ o, Boxed h v i t o := by
  have run : Assign.freshBox prototype remember h v = some (.normal i,t) := by
    cases v with
    | object => exact False.elim (live rfl)
    | symbol => exact step
    | primitive x => cases x <;> first | exact step | exact False.elim (live rfl)
  obtain ⟨_,o,wrap,id,fresh,node,slot,frame⟩ := Assign.freshBox_effect run
  cases id
  exact ⟨_,fresh,node,wrap,slot,frame⟩

theorem Boxed.length (b : Boxed h (.primitive (.text s)) i t o)
    (call : Calls State) (n : Nat) :
    Get call t i lengthKey (.object i) (n+1) (.normal (num s.length),t) := by
  have own : o.own lengthKey = some (.data (num s.length) false false false) := by
    rw [StringIndex.wrapper b.wrapped];rfl
  exact ⟨_,.own b.node own,.data⟩

theorem Boxed.unit (b : Boxed h (.primitive (.text s)) i t o)
    (small : s.length ≤ Arrays.maxLength) (call : Calls State) (n : Nat)
    {j : Nat} (valid : j < s.length) :
    Get call t i (indexKey j) (.object i) (n+1) (.normal (.primitive (.text [s[j]])),t) := by
  have own : o.own (indexKey j) = some (StringIndex.data s[j]) := by
    rw [StringIndex.wrapper b.wrapped,StringIndex.own,StringIndex.base_separate small _ j valid]
    exact (StringIndex.property_iff small).mpr ⟨_,valid,rfl,rfl⟩
  exact ⟨_,.own b.node own,.data⟩

theorem primitive_no_length (x : V) (live : prototype x ≠ none)
    (other : ∀ s, x ≠ .primitive (.text s)) (call : Calls State)
    (step : toObject initial x = some (.normal i,t)) :
    Get call t i lengthKey (.object i) t.nodes.length (.normal .undef,t) := by
  cases x with
  | object => exact False.elim (live rfl)
  | symbol => cases step;exact get_iff.mpr rfl
  | primitive v =>
    cases v with
    | text s => exact False.elim (other s rfl)
    | null | undef => exact False.elim (live rfl)
    | _ => cases step;exact get_iff.mpr rfl
end JsProof.Test262.TypedSetPrimitive
