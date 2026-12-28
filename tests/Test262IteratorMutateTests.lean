import Test262IteratorMutate
import Test262Reflexivity

/-!
Synthetic grammar and semantic controls. All positive and negative
checks use kernel reduction on examples independent of the upstream suite.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorMutate
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
set_option Elab.async false
set_option maxHeartbeats 4800000
set_option exponentiation.threshold 4096


#print axioms JsProof.Test262.IteratorMutate.assigned
#print axioms JsProof.Test262.IteratorMutate.increased
#print axioms JsProof.Test262.IteratorMutate.erased
#print axioms JsProof.Test262.IteratorMutate.spliced
#print axioms JsProof.Test262.IteratorMutate.script_this
#print axioms JsProof.Test262.IteratorMutate.bound
#print axioms JsProof.Test262.IteratorMutate.shrink
#print axioms JsProof.Test262.IteratorMutate.ordered
#print axioms JsProof.Test262.IteratorMutate.no_read
#print axioms JsProof.Test262.IteratorMutate.done_in_getter
#print axioms JsProof.Test262.IteratorMutate.checked_constant
#print axioms JsProof.Test262.IteratorMutate.stopped
#print axioms JsProof.Test262.IteratorMutate.not_started
#print axioms JsProof.Test262.IteratorMutate.run_iff
#print axioms JsProof.Test262.IteratorMutate.Passed.agrees
#print axioms JsProof.Test262.IteratorMutate.check_iff
#print axioms JsProof.Test262.IteratorMutate.Passed.unique
#print axioms JsProof.Test262.IteratorMutate.passBoth
#print axioms JsProof.Test262.IteratorMutate.lexAll
#print axioms JsProof.Test262.IteratorMutate.parse
#print axioms JsProof.Test262.IteratorMutate.Program.both

def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).any Program.both
  | _ => false

theorem append_after_start : accepted "var arrayIndex=-1;var originalLength=2;var obj={length:originalLength,0:3,1:5};var array=[3,5];function mapFn(value,index){arrayIndex++;assert.sameValue(value,obj[arrayIndex]);assert.sameValue(index,arrayIndex);obj[originalLength+arrayIndex]=2*arrayIndex+1;return obj[arrayIndex];}var a=Array.from(obj,mapFn);assert.sameValue(a.length,array.length);for(var j=0;j<a.length;j++){assert.sameValue(a[j],array[j]);}" = true :=
  by kernel_rfl

theorem live_splice : accepted "var originalArray=[7,-1,9,5];var array=[7,-1,9,5];var a=[];var arrayIndex=-1;function mapFn(value,index){this.arrayIndex++;assert.sameValue(value,array[this.arrayIndex]);assert.sameValue(index,this.arrayIndex);array.splice(array.length-1,1);return 6;}a=Array.from(array,mapFn,this);assert.sameValue(a.length,originalArray.length/2);for(var j=0;j<originalArray.length/2;j++){assert.sameValue(a[j],6);}" = true :=
  by kernel_rfl

theorem write_into_hole : accepted "var array=[8,,0];var arrayIndex=-1;function mapFn(value,index){arrayIndex++;if(index+1<array.length){array[index+1]=8;}assert.sameValue(value,8);assert.sameValue(index,arrayIndex);return value;}var a=Array.from(array,mapFn);assert.sameValue(a.length,array.length);for(var j=0;j<a.length;j++){assert.sameValue(a[j],8);}" = true :=
  by kernel_rfl

theorem copy_extremes : accepted "var array=[Number.MIN_VALUE,Number.MAX_VALUE,NaN,-0];var arrayIndex=-1;function mapFn(value,index){this.arrayIndex++;assert.sameValue(value,array[this.arrayIndex]);assert.sameValue(index,this.arrayIndex);return value;}var a=Array.from(array,mapFn,this);assert.sameValue(a.length,array.length);assert.sameValue(a[0],Number.MIN_VALUE);assert.sameValue(a[1],Number.MAX_VALUE);assert.sameValue(a[2],Number.NaN);assert.sameValue(a[3],-0);" = true :=
  by kernel_rfl

theorem side_effect : accepted "var array=[6,12];var obj={[Symbol.iterator](){return {index:0,next(){return {value:this.val,done:this.isDone};},isDone:false,get val(){this.index++;if(this.index>2){this.isDone=true;}return 3<<this.index;}};}};var a=Array.from.call(Object,obj);assert.sameValue(typeof a,typeof {});for(var j=0;j<a.length;j++){assert.sameValue(a[j],array[j]);}" = true :=
  by kernel_rfl

theorem unread : accepted "var array=[6,12];var obj={[Symbol.iterator](){return {index:0,next(){throw new Test262Error();},isDone:false,get val(){this.index++;if(this.index>2){this.isDone=true;}return 3<<this.index;}};}};assert.throws(Test262Error,function(){Array.from(obj);});" = true :=
  by kernel_rfl

theorem incorrect_initial : accepted "var arrayIndex=-1;var originalLength=2;var obj={length:originalLength,0:5,1:5};var array=[3,5];function mapFn(value,index){arrayIndex++;assert.sameValue(value,obj[arrayIndex]);assert.sameValue(index,arrayIndex);obj[originalLength+arrayIndex]=2*arrayIndex+1;return obj[arrayIndex];}var a=Array.from(obj,mapFn);assert.sameValue(a.length,array.length);for(var j=0;j<a.length;j++){assert.sameValue(a[j],array[j]);}" = false :=
  by kernel_rfl

theorem postfix_line : accepted "var arrayIndex=-1;var originalLength=2;var obj={length:originalLength,0:3,1:5};var array=[3,5];function mapFn(value,index){arrayIndex\n++;assert.sameValue(value,obj[arrayIndex]);assert.sameValue(index,arrayIndex);obj[originalLength+arrayIndex]=2*arrayIndex+1;return obj[arrayIndex];}var a=Array.from(obj,mapFn);assert.sameValue(a.length,array.length);for(var j=0;j<a.length;j++){assert.sameValue(a[j],array[j]);}" = false :=
  by kernel_rfl

theorem wrong_return : accepted "var originalArray=[7,-1,9,5];var array=[7,-1,9,5];var a=[];var arrayIndex=-1;function mapFn(value,index){this.arrayIndex++;assert.sameValue(value,array[this.arrayIndex]);assert.sameValue(index,this.arrayIndex);array.splice(array.length-1,1);return 5;}a=Array.from(array,mapFn,this);assert.sameValue(a.length,originalArray.length/2);for(var j=0;j<originalArray.length/2;j++){assert.sameValue(a[j],6);}" = false :=
  by kernel_rfl

theorem stale_future : accepted "var array=[8,,0];var arrayIndex=-1;function mapFn(value,index){arrayIndex++;if(index+1<array.length){array[index+1]=7;}assert.sameValue(value,8);assert.sameValue(index,arrayIndex);return value;}var a=Array.from(array,mapFn);assert.sameValue(a.length,array.length);for(var j=0;j<a.length;j++){assert.sameValue(a[j],8);}" = false :=
  by kernel_rfl

theorem changed_zero : accepted "var array=[Number.MIN_VALUE,Number.MAX_VALUE,NaN,-0];var arrayIndex=-1;function mapFn(value,index){this.arrayIndex++;assert.sameValue(value,array[this.arrayIndex]);assert.sameValue(index,this.arrayIndex);return value;}var a=Array.from(array,mapFn,this);assert.sameValue(a.length,array.length);assert.sameValue(a[0],Number.MIN_VALUE);assert.sameValue(a[1],Number.MAX_VALUE);assert.sameValue(a[2],Number.NaN);assert.sameValue(a[3],0);" = false :=
  by kernel_rfl

theorem stale_read : accepted "var array=[6,6];var obj={[Symbol.iterator](){return {index:0,next(){return {value:this.val,done:this.isDone};},isDone:false,get val(){this.index++;if(this.index>2){this.isDone=true;}return 3<<this.index;}};}};var a=Array.from.call(Object,obj);assert.sameValue(typeof a,typeof {});for(var j=0;j<a.length;j++){assert.sameValue(a[j],array[j]);}" = false :=
  by kernel_rfl

theorem not_shift : accepted "var array=[6,12];var obj={[Symbol.iterator](){return {index:0,next(){return {value:this.val,done:this.isDone};},isDone:false,get val(){this.index++;if(this.index>2){this.isDone=true;}return 3< <this.index;}};}};var a=Array.from.call(Object,obj);assert.sameValue(typeof a,typeof {});for(var j=0;j<a.length;j++){assert.sameValue(a[j],array[j]);}" = false :=
  by kernel_rfl

theorem incorrect_exception : accepted "var array=[6,12];var obj={[Symbol.iterator](){return {index:0,next(){throw new Test262Error();},isDone:false,get val(){this.index++;if(this.index>2){this.isDone=true;}return 3<<this.index;}};}};assert.throws(TypeError,function(){Array.from(obj);});" = false :=
  by kernel_rfl
end JsProof.Test262.IteratorMutate
