import ObjectTypedJoin
import ObjectStringConversion
import Test262BigIntWidthInputs
import Test262TypedWindow

/-!
A simple numeric column folds to text using the same append limit as
ArrayJoin. A successful fold yields a trace of actual typed indexed Gets.
No ordinary length lookup is part of the loop.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedJoin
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

def codec : Strings.Codec := ⟨NumberText.render,BigIntWidth.decimal,NumericText.toNumber⟩
def digits : Datum → Option Text
  | .number n => do
    let .normal units ← codec.asText (.primitive (.number n)) | none
    return units
  | .big z => do
    let .normal units ← codec.asText (.primitive (.big z)) | none
    return units
  | .undef => some []
  | _ => none

def front (separator : Text) : Nat → Text → Option Text
  | 0,acc => some acc
  | _+1,acc => ArrayJoin.append acc separator

def fold (sep : Text) : Nat → Text → Column → Option Text
  | _,acc,[] => some acc
  | k,acc,x::xs => do
    let head ← front sep k acc
    let units ← digits x
    fold sep (k+1) (← ArrayJoin.append head units) xs

variable {S : Type}

def base (a : Snapshot) : ArraySearch.Ops S where
  get h i key := TypedArrayIndex.fetch (fun _ _ _ t => (.typeError,t)) a h key (.object i) 1
  box _ _ := none
  has _ _ _ := none
  convert _ _ := none

def strings (conv : Conversion.Operations S) : Strings.Ops S :=
  ⟨codec,conv,Symbols.Constant.toPrimitive.id,fun _ _ => none⟩

def ops (conv : Conversion.Operations S) (a : Snapshot) : ArrayJoin.Ops S :=
  ⟨base a,Strings.toText (strings conv)⟩

variable {conv : Conversion.Operations S} {a : Snapshot} {h : Heap S}
  {d : Datum} {sep acc s : Text} {xs : Column} {k n : Nat}

theorem digit {x : Datum} (known : (do
    let .normal units ← codec.asText (.primitive x) | none
    return units) = some s) : codec.asText (.primitive x) = some (.normal s) := by
  obtain ⟨value,eq,rest⟩ := unpack known
  cases value with
  | normal units => cases rest;exact eq
  | _ => cases rest

theorem element (literal : digits d = some s) :
    ArrayJoin.element (ops conv a) h (.primitive d) = some (.normal s,h) := by
  cases d with
  | undef => cases literal;rfl
  | number n | big n =>
    have ok := digit (x:=_) literal
    change (codec.asText _).map (fun result => (result,h)) = _
    rw [ok]
    rfl
  | _ => cases literal

def ReadFrom (a : Snapshot) (i : Nat) (xs : Column) :=
  ∀ j x, atIndex xs j = some x → ∀ (S : Type) (h : Heap S),
    (base a).get h a.record.id (Assign.indexKey (i+j)) = some (.normal (.primitive x),h)

theorem readFrom (indexed : Indexed a.record a.little a.bytes xs) : ReadFrom a 0 xs := by
  intro j x hit T t
  rw [Nat.zero_add]
  exact indexed j x hit T _ t 1

theorem ReadFrom.tail (src : ReadFrom a k (d::xs)) : ReadFrom a (k+1) xs := by
  intro j x hit T t
  rw [Nat.add_assoc,Nat.add_comm 1]
  exact src (j+1) x hit T t

theorem visited (read : ReadFrom a k xs) (size : n = k + xs.length)
    (run : fold sep k acc xs = some s) :
    Visits (ops conv a) ⟨a.record.id,n,sep⟩ h k acc (.normal s,h) xs.length := by
  induction xs generalizing k acc with
  | nil =>
    cases run
    exact .done (Nat.not_lt.mpr (Nat.le_of_eq size))
  | cons d xs ih =>
    obtain ⟨start,init,rest⟩ := unpack run
    obtain ⟨piece,hit,rest⟩ := unpack rest
    obtain ⟨next,join,more⟩ := unpack rest
    have tailSize : n = k+1+xs.length := by
      rw [Nat.add_assoc,Nat.add_comm 1];exact size
    refine .more ?_ (ArrayJoin.advance_iff.mpr ⟨start,piece,?_,?_,join⟩)
      (ih read.tail tailSize more)
    · change k < n
      rw [tailSize]
      exact Nat.le_add_right _ _
    · cases k <;> exact init
    · exact ArrayJoin.read_normal.mpr ⟨_,h,read 0 d rfl S h,element hit⟩
end JsProof.Test262.TypedJoin
