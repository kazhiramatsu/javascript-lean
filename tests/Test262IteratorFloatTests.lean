import Test262IteratorFloat
import Test262Reflexivity

/-!
Independent special values and OOB writes.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorFloat
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open TypedArrays (Element Witness Fixed)
open DataViews (Bytes zeros Span Stores Update Encoding Admits)
open TypedArrayResize (format)
open TypedArrayWrite (Layout ElementWrite)
open IteratorResize (owner)
open ArraySearch (Method Query Request Trail Visits Searches)
open KeyedTable.Read (take datum Reader number)
open Assign (lengthKey indexKey)
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.IteratorFloat.lexAll
#print axioms JsProof.Test262.IteratorFloat.parse
#print axioms JsProof.Test262.IteratorFloat.verify
#print axioms JsProof.Test262.IteratorFloat.member
#print axioms JsProof.Test262.IteratorFloat.cases_float
#print axioms JsProof.Test262.IteratorFloat.cast
#print axioms JsProof.Test262.IteratorFloat.encode
#print axioms JsProof.Test262.IteratorFloat.length
#print axioms JsProof.Test262.IteratorFloat.span_eq
#print axioms JsProof.Test262.IteratorFloat.exact_index
#print axioms JsProof.Test262.IteratorFloat.valid
#print axioms JsProof.Test262.IteratorFloat.outside
#print axioms JsProof.Test262.IteratorFloat.permitted
#print axioms JsProof.Test262.IteratorFloat.assignment
#print axioms JsProof.Test262.IteratorFloat.apply_cell
#print axioms JsProof.Test262.IteratorFloat.applies_outside
#print axioms JsProof.Test262.IteratorFloat.selected
#print axioms JsProof.Test262.IteratorFloat.fresh
#print axioms JsProof.Test262.IteratorFloat.write_ok
#print axioms JsProof.Test262.IteratorFloat.Effects.image
#print axioms JsProof.Test262.IteratorFloat.available
#print axioms JsProof.Test262.IteratorFloat.concrete
#print axioms JsProof.Test262.IteratorFloat.independent
#print axioms JsProof.Test262.IteratorFloat.measured
#print axioms JsProof.Test262.IteratorFloat.prepared
#print axioms JsProof.Test262.IteratorFloat.present
#print axioms JsProof.Test262.IteratorFloat.descriptor
#print axioms JsProof.Test262.IteratorFloat.captured
#print axioms JsProof.Test262.IteratorFloat.snapshot
#print axioms JsProof.Test262.IteratorFloat.observed
#print axioms JsProof.Test262.IteratorFloat.Checked.hit
#print axioms JsProof.Test262.IteratorFloat.Checked.miss
#print axioms JsProof.Test262.IteratorFloat.all_checked
#print axioms JsProof.Test262.IteratorFloat.completes
#print axioms JsProof.Test262.IteratorFloat.sound
#print axioms JsProof.Test262.IteratorFloat.passBoth

def sample (s : String) :=
  match lexAll s with
  | .ok ts => (parse ts).any verify
  | _ => false

theorem nan_present : sample "for(let ctor of floatCtors){const rab=CreateResizableArrayBuffer(2*ctor.BYTES_PER_ELEMENT,8*ctor.BYTES_PER_ELEMENT);const lengthTracking=new ctor(rab);lengthTracking[1]=NaN;assert(Array.prototype.includes.call(lengthTracking,NaN));assert.sameValue(Array.prototype.indexOf.call(lengthTracking,NaN),-1);}" = true := by kernel_rfl
#print axioms JsProof.Test262.IteratorFloat.nan_present

theorem nan_ignored : sample "for(let ctor of floatCtors){const rab=CreateResizableArrayBuffer(2*ctor.BYTES_PER_ELEMENT,8*ctor.BYTES_PER_ELEMENT);const lengthTracking=new ctor(rab);lengthTracking[0]=-Infinity;lengthTracking[2]=NaN;lengthTracking[1]=Infinity;assert(!Array.prototype.includes.call(lengthTracking,NaN));assert.sameValue(Array.prototype.lastIndexOf.call(lengthTracking,Infinity),1);}" = true := by kernel_rfl
#print axioms JsProof.Test262.IteratorFloat.nan_ignored

theorem overwrite : sample "for(let ctor of floatCtors){const rab=CreateResizableArrayBuffer(2*ctor.BYTES_PER_ELEMENT,8*ctor.BYTES_PER_ELEMENT);const lengthTracking=new ctor(rab);lengthTracking[0]=-0;lengthTracking[1]=NaN;lengthTracking[1]=5;assert.sameValue(Array.prototype.indexOf.call(lengthTracking,0),0);assert(!Array.prototype.includes.call(lengthTracking,NaN));}" = true := by kernel_rfl
#print axioms JsProof.Test262.IteratorFloat.overwrite

theorem invalid_index : sample "for(let ctor of floatCtors){const rab=CreateResizableArrayBuffer(2*ctor.BYTES_PER_ELEMENT,8*ctor.BYTES_PER_ELEMENT);const lengthTracking=new ctor(rab);lengthTracking[2]=NaN;assert(Array.prototype.includes.call(lengthTracking,NaN));assert.sameValue(Array.prototype.indexOf.call(lengthTracking,NaN),-1);}" = false := by kernel_rfl
#print axioms JsProof.Test262.IteratorFloat.invalid_index

theorem wrong_nan_equality : sample "for(let ctor of floatCtors){const rab=CreateResizableArrayBuffer(2*ctor.BYTES_PER_ELEMENT,8*ctor.BYTES_PER_ELEMENT);const lengthTracking=new ctor(rab);lengthTracking[1]=NaN;assert(Array.prototype.includes.call(lengthTracking,NaN));assert.sameValue(Array.prototype.indexOf.call(lengthTracking,NaN),1);}" = false := by kernel_rfl
#print axioms JsProof.Test262.IteratorFloat.wrong_nan_equality

theorem wrong_array : sample "for(let ctor of floatCtors){const rab=CreateResizableArrayBuffer(2*ctor.BYTES_PER_ELEMENT,8*ctor.BYTES_PER_ELEMENT);const lengthTracking=new ctor(rab);lengthTracking[0]=-Infinity;lengthTracking[2]=NaN;lengthTracking[1]=Infinity;assert(!Array.prototype.includes.call(lengthTracking,NaN));assert.sameValue(Array.prototype.lastIndexOf.call(fixedLength,Infinity),1);}" = false := by kernel_rfl
#print axioms JsProof.Test262.IteratorFloat.wrong_array

theorem rounding_required : sample "for(let ctor of floatCtors){const rab=CreateResizableArrayBuffer(2*ctor.BYTES_PER_ELEMENT,8*ctor.BYTES_PER_ELEMENT);const lengthTracking=new ctor(rab);lengthTracking[0]=-0;lengthTracking[1]=NaN;lengthTracking[1]=2049;assert.sameValue(Array.prototype.indexOf.call(lengthTracking,0),0);assert(!Array.prototype.includes.call(lengthTracking,NaN));}" = false := by kernel_rfl
#print axioms JsProof.Test262.IteratorFloat.rounding_required

theorem incomplete : sample "for(let ctor of floatCtors){const rab=CreateResizableArrayBuffer(2*ctor.BYTES_PER_ELEMENT,8*ctor.BYTES_PER_ELEMENT);const lengthTracking=new ctor(rab);lengthTracking[1]=NaN;assert(Array.prototype.includes.call(lengthTracking,NaN));assert.sameValue(Array.prototype.indexOf.call(lengthTracking,NaN),-1);};" = false := by kernel_rfl
#print axioms JsProof.Test262.IteratorFloat.incomplete

end JsProof.Test262.IteratorFloat
