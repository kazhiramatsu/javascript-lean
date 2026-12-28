import Test262TypedSetPrimitiveBox
import Test262BigIntConversionCast

/-!
String-valued elements enter ToBigInt, not the BigInt constructor.
A thrown SyntaxError is a fresh object. At the representation boundary
the edit records the pre-storage scalar separately from the observed cell.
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

def hooks : Hooks Trace where
  call _ _ _ h := (.typeError,h)
  callable _ := false

def syntaxFailure (h : Memory) : Outcome State Unit :=
  let (id,t) := h.allocate {prototype:=some 6}
  (.throwValue (.object id),{t with extra:={h.extra with
    data:={h.extra.data with syntaxError:=some id}}})

def write (normalize : Datum → Option Datum) (h : Memory) (i : Nat) (d : Datum) :
    Option (Outcome State Unit) := do
  if h.extra.detached then return (.normal (),h)
  return (.normal (),TypedSetStore.recordEdit h ⟨i,d,← normalize d⟩)

def put (normalize : Datum → Option Datum) (big : Bool) (h : Memory) (dst i : Nat)
    (v : V) : Option (Outcome State Unit) := do
  guard (dst = targetId)
  if big then
    match ← BigIntConversion.toBigInt v with
    | .typeError => return (.typeError,h)
    | .syntaxError => return syntaxFailure h
    | .value z => return ← write normalize h i (.big z)
    | _ => none
  else
    match v with
    | .symbol _ => return (.typeError,h)
    | .object _ => none
    | .primitive d =>
      match ← TypedArrayWrite.scalar false d with
      | .typeError => return (.typeError,h)
      | .normal x => return ← write normalize h i x
      | .throwValue _ => none

def machine (convert : Datum → Option Datum) (k : Family) (n : Nat) : Ops State :=
  {TypedSetStore.ops k n hooks with box:=toObject,put:=put convert (isBig k)}

def ops := machine some

theorem represented {k : Family} {e : Element} {f : Factory} {n : Nat} {half : Bool}
    (convert : Datum → Option Datum) (single : k ≠ .all)
    (seen : e ∈ k.elements half) (size : (record n e f).length = some n) :
    Representative (machine convert k n) n e f := by
  have layout := TypedSetStore.represented hooks single seen size
  exact ⟨layout.brand,layout.current⟩

variable {s : Text} {i : Nat} {z : Int} {x : Number} {h : Memory} {v : V}
  {normalize : Datum → Option Datum}

theorem integer (valid : BigIntConversion.Converted v (.value z)) :
    put normalize true h targetId i v = write normalize h i (.big z) := by
  rw [put.eq_def,guard,ite_eq_left rfl]
  rw [BigIntConversion.conversion_iff.mpr valid]
  rfl

theorem integer_invalid (bad : ∀ z, ¬ BigIntText.Literal s z) :
    put normalize true h targetId i (.primitive (.text s)) = some (syntaxFailure h) := by
  rw [put.eq_def,guard,ite_eq_left rfl]
  rw [BigIntConversion.string_error.mpr bad];rfl

theorem integer_wrong (bad : BigIntConversion.Converted v .typeError) :
    put normalize true h targetId i v = some (.typeError,h) := by
  rw [put.eq_def,guard,ite_eq_left rfl]
  rw [BigIntConversion.conversion_iff.mpr bad];rfl

theorem numeric (parsed : NumericText.toNumber s = some x) :
    put normalize false h targetId i (.primitive (.text s)) =
      write normalize h i (.number x) := by
  rw [put.eq_def,guard,ite_eq_left rfl]
  change (TypedArrayWrite.scalar false (.text s)).bind _ = _
  rw [TypedArrayWrite.scalar,parsed]
  rfl

theorem stored {d r : Datum} (live : h.extra.detached = false) (ok : normalize d = some r) :
    write normalize h i d = some (.normal (),TypedSetStore.recordEdit h ⟨i,d,r⟩) := by
  rw [write,live,ok];rfl
end JsProof.Test262.TypedSetPrimitive
