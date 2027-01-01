import FlowTypedArrayConcreteCreate
import FlowTypedFillBytes
import FlowLinearFetch
import Test262TypedArrayConversionField

/-! Execute the write and decode the actual bytes at index zero. A
pointwise memory relation lets a deterministic machine replay each
relational Stores witness, without identifying functions by their graphs.
The original guarantee over all admitted NaN encodings is preserved. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
namespace JsProof.Test262.TypedArrayConversionComposition
open TypedArrayConversion
open Objects.DataViews (Bytes zeros)
open ByteConversions (Field Row Column atIndex)
open Values (Datum)
open TypedFill (Same identical)
open Flow.Linear (Code machine expansion effect fetch require require_iff)
open Flow (Runs)
variable {d src dst : Device} {f : Field} {le : Bool} {x y : Datum} {s t h k : Bytes}
open Objects.TypedArrays (Fixed)
open Flow.Linear (fetch_runs fetch_done)

def primitive : Objects.Value → Option Datum
  | .primitive v => some v
  | _ => none

theorem primitive_iff {v : Objects.Value} :
    primitive v = some y ↔ v = .primitive y := by
  cases v <;> constructor <;> intro e <;> cases e <;> rfl

def assign (d : Device) (le : Bool) (x : Datum) : Code Bytes Datum :=
  fetch (ByteConversions.number x) fun n =>
    fetch (d.field.format.encode (ByteConversions.input d.field n)) fun pair =>
      .read fun old =>
        .write ((d.array.span le 0).write pair.1 old) <|
          .read fun now => fetch (primitive (d.array.get d.field.format le 0 now)) .done

theorem assign_iff :
    Runs machine (assign d le x) s y t ↔
      ∃ n word nan, ByteConversions.number x = some n ∧
        d.field.format.encode (ByteConversions.input d.field n) = some (word,nan) ∧
        (d.array.span le 0).write word s = t ∧ d.array.get d.field.format le 0 t = .primitive y := by
  rw [assign,fetch_runs]
  constructor
  · rintro ⟨n,num,step⟩
    obtain ⟨⟨word,nan⟩,enc,move⟩ := fetch_runs.mp step
    rw [Runs.read_iff,Runs.write_iff,Runs.read_iff,fetch_done,primitive_iff] at move
    obtain ⟨read,rfl⟩ := move
    exact ⟨n,word,nan,num,enc,rfl,read⟩
  · rintro ⟨n,word,nan,num,enc,rfl,read⟩
    refine ⟨n,num,fetch_runs.mpr ⟨(word,nan),enc,?_⟩⟩
    rw [Runs.read_iff,Runs.write_iff,Runs.read_iff,fetch_done,primitive_iff]
    exact ⟨read,rfl⟩

theorem sound (live : Live d) (run : Runs machine (assign d le x) s y t) :
    Written d le x y s t := by
  obtain ⟨n,word,nan,num,enc,rfl,read⟩ := assign_iff.mp run
  have width : d.field.format.width = d.array.kind.bytes := (signature d.field).2.2.1
  have valid : 0 < d.array.count := live.nonempty
  have store := (d.array.span le 0).stores word s
  have small : word < 256 ^ (d.array.span le 0).width := by
    change word < 256 ^ d.array.kind.bytes
    rw [← width]
    exact (Objects.DataViews.Format.encoded enc).1
  have decoded := read
  rw [Fixed.get,ite_eq_left valid,store.recovered,Nat.mod_eq_of_lt small] at decoded
  obtain ⟨_,step⟩ := d.array.setRead le width valid enc decoded s
  obtain ⟨_,_,encoding,_,allowed⟩ := step.effect
  cases Option.some.inj (enc.symm.trans encoding)
  exact ⟨live,n,num,⟨width,valid,⟨word,nan,enc,store,allowed⟩,read⟩⟩

theorem same_get (same : Same s t) (d : Device) (le : Bool) :
    d.array.get d.field.format le 0 s = d.array.get d.field.format le 0 t := by
  rw [Fixed.get,Fixed.get,TypedFill.same_read same]

theorem realize (ok : Written d le x y h k) (same : Same s h) :
    ∃ t, Runs machine (assign d le x) s y t ∧ Same t k := by
  obtain ⟨n,num,step⟩ := ok.stored
  obtain ⟨word,nan,enc,stored,_⟩ := step.effect
  have linked := TypedFill.same_write same stored
  exact ⟨_,assign_iff.mpr ⟨n,word,nan,num,enc,rfl,(same_get linked d le).trans ok.read⟩,linked⟩

end JsProof.Test262.TypedArrayConversionComposition
