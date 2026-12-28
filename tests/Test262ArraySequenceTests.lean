import Test262ArraySequence
import Test262Reflexivity

/-!
Synthetic reset, observation, decimal index, helper and control
checks. The upper edge is checked by a universal arithmetic proof.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArraySequence
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word Reader)
open IteratorCopy.Read (endAssertion)
open IteratorBuild.Read (same)
open IteratorBuild.Id (root arrayProto arrayCtor)
open ArrayOf (initial globalId)
open Assign (lengthKey indexKey)
open CountedLoop (Declared Runs Finished Along value)
open TopLevel (Env)
open Arrays

set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096

#print axioms JsProof.Objects.CountedLoop.Along.run
#print axioms JsProof.Objects.CountedLoop.Along.fresh
#print axioms JsProof.Objects.CountedLoop.Along.again
#print axioms JsProof.Objects.Arrays.Sparse.initial
#print axioms JsProof.Objects.Arrays.Sparse.Built.absent
#print axioms JsProof.Objects.Arrays.Sparse.Built.put
#print axioms JsProof.Objects.Arrays.Sparse.Built.next
#print axioms JsProof.Objects.Arrays.Sparse.Valid.built
#print axioms JsProof.Objects.Arrays.Sparse.Valid.prefix
#print axioms JsProof.Objects.Arrays.Sparse.Valid.write
#print axioms JsProof.Objects.Arrays.Powers.two
#print axioms JsProof.Objects.Arrays.Powers.exact
#print axioms JsProof.Objects.Arrays.Powers.valid
#print axioms JsProof.Objects.Arrays.Powers.at_limit
#print axioms JsProof.Objects.Arrays.Powers.writes
#print axioms JsProof.Objects.Arrays.Powers.reads
#print axioms JsProof.Objects.Arrays.Powers.both
#print axioms JsProof.Test262.ArraySequence.lexAll
#print axioms JsProof.Test262.ArraySequence.parse
#print axioms JsProof.Test262.ArraySequence.verify
#print axioms JsProof.Test262.ArraySequence.Read.no_split_increment
#print axioms JsProof.Test262.ArraySequence.current
#print axioms JsProof.Test262.ArraySequence.created
#print axioms JsProof.Test262.ArraySequence.call
#print axioms JsProof.Test262.ArraySequence.probe_iff
#print axioms JsProof.Test262.ArraySequence.no_setter
#print axioms JsProof.Test262.ArraySequence.item_iff
#print axioms JsProof.Test262.ArraySequence.inside
#print axioms JsProof.Test262.ArraySequence.populated
#print axioms JsProof.Test262.ArraySequence.lookup
#print axioms JsProof.Test262.ArraySequence.result
#print axioms JsProof.Test262.ArraySequence.checked
#print axioms JsProof.Test262.ArraySequence.Program.executes
#print axioms JsProof.Test262.ArraySequence.checked_iff
#print axioms JsProof.Test262.ArraySequence.verify_iff
#print axioms JsProof.Test262.ArraySequence.passBoth

def sample (s : String) (helper : Bool) :=
  match lexAll s with
  | .ok ts => (parse ts).any (verify helper)
  | _ => false

theorem overwritten : sample "var x=Array(8,1);for(var i=0;i<2;i++){var result=true;if(x[i]!==i){result=false;}}assert.sameValue(result,true,'last');" false = true := by kernel_rfl
#print axioms JsProof.Test262.ArraySequence.overwritten

theorem different : sample "var x=new Array(0,4,9);for(var i=0;i<3;i++){var result=true;if(x[i]!==i){result=false;}}assert.sameValue(result,false,'last');" false = true := by kernel_rfl
#print axioms JsProof.Test262.ArraySequence.different

theorem incorrect : sample "var x=new Array(0,4,9);for(var i=0;i<3;i++){var result=true;if(x[i]!==i){result=false;}}assert.sameValue(result,true,'last');" false = false := by kernel_rfl
#print axioms JsProof.Test262.ArraySequence.incorrect

theorem singleton : sample "var x=new Array(0);for(var i=0;i<1;i++){var result=true;if(x[i]!==i){result=false;}}assert.sameValue(result,true,'last');" false = false := by kernel_rfl
#print axioms JsProof.Test262.ArraySequence.singleton

theorem too_short : sample "var x=Array(0,1);for(var i=0;i<3;i++){var result=true;if(x[i]!==i){result=false;}}assert.sameValue(result,true,'last');" false = false := by kernel_rfl
#print axioms JsProof.Test262.ArraySequence.too_short

theorem split_increment : sample "var x=Array(0,1);for(var i=0;i<2;i/*\n*/++){var result=true;if(x[i]!==i){result=false;}}assert.sameValue(result,true,'last');" false = false := by kernel_rfl
#print axioms JsProof.Test262.ArraySequence.split_increment

theorem holes : sample "var x=[];var k=1;for(var i=0;i<3;i++){k=k*2;x[k-2]=k;}k=1;for(i=0;i<2;i++){k=k*2;assert.sameValue(x[k-2],k,'sentinel');}" false = true := by kernel_rfl
#print axioms JsProof.Test262.ArraySequence.holes

theorem beyond : sample "var x=[];var k=1;for(var i=0;i<34;i++){k=k*2;x[k-2]=k;}k=1;for(i=0;i<33;i++){k=k*2;assert.sameValue(x[k-2],k,'sentinel');}" false = false := by kernel_rfl
#print axioms JsProof.Test262.ArraySequence.beyond

theorem observing_unwritten : sample "var x=[];var k=1;for(var i=0;i<3;i++){k=k*2;x[k-2]=k;}k=1;for(i=0;i<5;i++){k=k*2;assert.sameValue(x[k-2],k,'sentinel');}" false = false := by kernel_rfl
#print axioms JsProof.Test262.ArraySequence.observing_unwritten

theorem constructor_probe : sample "assert.sameValue(isConstructor(Array),true,'built-in');new Array();" true = true := by kernel_rfl
#print axioms JsProof.Test262.ArraySequence.constructor_probe

theorem helper_required : sample "assert.sameValue(isConstructor(Array),true,'built-in');new Array();" false = false := by kernel_rfl
#print axioms JsProof.Test262.ArraySequence.helper_required
end JsProof.Test262.ArraySequence
