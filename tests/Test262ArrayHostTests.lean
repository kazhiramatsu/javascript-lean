import Test262ArrayHost
import Test262Reflexivity

/-!
Synthetic generic method probes and sparse search controls.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayHost
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text datum Reader)
open IteratorCopy.Read (endAssertion)
open IteratorBuild.Read (same)
open IteratorCells (State Memory plain literal realm)
open IteratorCells.Read (binding)
open IteratorCells.Id (root source global mapFn control expected repeated)
open Assign (lengthKey indexKey)
open Iteration
open Assignments (ascii)

open ArrayThis (methodId variableSlot)
open IteratorCells.Id (arrayProto arrayCtor)
open ArrayThis.Read (eq3 returned)
open ArrayPrepare.Read (small assertTrue)
open IteratorCells.Read (value elements)
open IteratorMutate (setValue assigned)
open ArrayThis (checkedField checked_get)
open ArrayPrepare (installed available functionProto callId)
open ArrayPrepare.Read (returning)
open IteratorCells.Read (declaration)
open ArrayOrder.Read (post)
open IteratorCells.Id (numberProto objectCtor errorProto)
open ArrayDelete.Read (location)
open Defaults (Formal arity)
open ArraySearch (Method Ops Trail Request)
open ArraySearch.Gap (Replayed Plain)

set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.ArrayHost.lexAll
#print axioms JsProof.Test262.ArrayHost.parse
#print axioms JsProof.Test262.ArrayHost.verify
#print axioms JsProof.Test262.ArrayHost.created
#print axioms JsProof.Test262.ArrayHost.establish
#print axioms JsProof.Test262.ArrayHost.establish_after
#print axioms JsProof.Test262.ArrayHost.number_writes
#print axioms JsProof.Test262.ArrayHost.function_length
#print axioms JsProof.Test262.ArrayHost.arguments_length
#print axioms JsProof.Test262.ArrayHost.shadowed
#print axioms JsProof.Test262.ArrayHost.data_coherent
#print axioms JsProof.Test262.ArrayHost.mapped_fields
#print axioms JsProof.Test262.ArrayHost.nested_distinct
#print axioms JsProof.Test262.ArrayHost.plain_ops
#print axioms JsProof.Test262.ArrayHost.member_before_search
#print axioms JsProof.Test262.ArrayHost.acted_iff
#print axioms JsProof.Test262.ArrayHost.complete_search
#print axioms JsProof.Test262.ArrayHost.sequence_iff
#print axioms JsProof.Test262.ArrayHost.run_iff
#print axioms JsProof.Test262.ArrayHost.verify_iff
#print axioms JsProof.Test262.ArrayHost.passBoth

def sample (s : String) (helper : Bool) :=
  match lexAll s with
  | .ok ts => (parse ts).any (verify helper)
  | _ => false

theorem date_probe : sample "var obj=new Date(88);obj[6]=true;obj.length=8;assert.sameValue(Array.prototype.lastIndexOf.call(obj,true),6);" false = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayHost.date_probe

theorem large_blank_gap : sample "var obj=new RegExp('ab');obj.length=123456;obj[2]=5;assert.sameValue(Array.prototype.lastIndexOf.call(obj,5),2);" false = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayHost.large_blank_gap

theorem syntax_error_slots : sample "var obj=new SyntaxError();obj.length=2;obj[2]=true;assert.sameValue(Array.prototype.indexOf.call(obj,true),-1);" false = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayHost.syntax_error_slots

theorem formal_count : sample "var obj=function(a,b=4){return a+b;};obj[1]=7;assert.sameValue(Array.prototype.indexOf.call(obj,obj[1]),-1);" false = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayHost.formal_count

theorem args_declaration : sample "function fun(){return arguments;}var obj=fun(9,2,2);assert.sameValue(Array.prototype.lastIndexOf.call(obj,2),2);" false = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayHost.args_declaration

theorem args_expression : sample "var obj=(function fun(){return arguments;}(7,2,2));assert.sameValue(Array.prototype.indexOf.call(obj,2),1);" false = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayHost.args_expression

theorem number_box : sample "Number.prototype[4]=isNaN;Number.prototype.length=7;assert.sameValue(Array.prototype.lastIndexOf.call(8,isNaN),4);" false = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayHost.number_box

theorem outside_map : sample "var targetObj=function(){};var func=function(a,b){arguments[9]=function(){};return Array.prototype.indexOf.call(arguments,targetObj)===1&&Array.prototype.lastIndexOf.call(arguments,arguments[9])===-1;};assert(func(8,targetObj));" false = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayHost.outside_map

theorem nested_objects : sample "var func=function(a,b){assert.sameValue(Array.prototype.indexOf.call(arguments,arguments[2]),0);assert.sameValue(Array.prototype.indexOf.call(arguments,arguments[1]),1);assert.sameValue(Array.prototype.lastIndexOf.call(arguments,arguments[4]),-1);};(function(){func(4,arguments,4,Object.prototype);})();" false = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayHost.nested_objects

theorem own_shadow : sample "Array.prototype[0]=Object;assert.sameValue([Object.prototype].indexOf(Object.prototype),0);" false = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayHost.own_shadow

theorem reject_asi : sample "function fun(){return\narguments;}var obj=fun(9);assert.sameValue(Array.prototype.indexOf.call(obj,9),0);" false = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayHost.reject_asi

theorem reject_pattern : sample "var obj=new RegExp('[');obj.length=3;obj[2]=5;assert.sameValue(Array.prototype.lastIndexOf.call(obj,5),2);" false = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayHost.reject_pattern

theorem reject_mapping : sample "var targetObj=function(){};var func=function(a,b){arguments[0]=function(){};return Array.prototype.indexOf.call(arguments,targetObj)===1&&Array.prototype.lastIndexOf.call(arguments,arguments[0])===0;};assert(func(8,targetObj));" false = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayHost.reject_mapping

theorem reject_miss : sample "var obj=new SyntaxError();obj.length=20000;obj[3]=true;assert.sameValue(Array.prototype.lastIndexOf.call(obj,true),-1);" false = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayHost.reject_miss

#print axioms JsProof.Objects.ArraySearch.Gap.position_index
#print axioms JsProof.Objects.ArraySearch.Gap.inside
#print axioms JsProof.Objects.ArraySearch.Gap.probe_missing
#print axioms JsProof.Objects.ArraySearch.Gap.one
#print axioms JsProof.Objects.ArraySearch.Gap.fill
#print axioms JsProof.Objects.ArraySearch.Gap.restore
#print axioms JsProof.Objects.ArraySearch.Gap.path_sound
#print axioms JsProof.Objects.ArraySearch.Gap.after_length
#print axioms JsProof.Objects.ArraySearch.Gap.ready_ops
#print axioms JsProof.Objects.ArraySearch.Gap.run_sound
#print axioms JsProof.Objects.ArraySearch.Gap.unabridged
#print axioms JsProof.Objects.ArraySearch.Gap.agreement
#print axioms JsProof.Objects.ArraySearch.Gap.plan_independent
def sparse := base (IteratorCells.sized 99 [(65,.flag true)])

theorem proposal_omission :
    ArraySearch.Gap.runWith (fun _ _ => []) ops sparse
      ⟨.lastIndexOf,.object source,flag true,none⟩ = none := by kernel_rfl

theorem hidden_parent :
    ArraySearch.Gap.runWith (fun _ _ => []) ops
      (sparse.setNode root (plain.put (indexKey 1) (.fresh (flag true))))
      ⟨.lastIndexOf,.object source,flag true,some (num 2)⟩ = none := by kernel_rfl

theorem reverse_limit :
    ArraySearch.Gap.run ops sparse ⟨.lastIndexOf,.object source,flag true,some (num 70)⟩ =
      some (.normal (num 65),sparse) := by kernel_rfl

theorem forward_limit :
    ArraySearch.Gap.run ops sparse ⟨.indexOf,.object source,flag true,some (num 64)⟩ =
      some (.normal (num 65),sparse) := by kernel_rfl

theorem includes_has_different_hole_semantics :
    ArraySearch.Gap.run ops sparse ⟨.includes,.object source,.primitive .undef,none⟩ =
      none := by kernel_rfl
end JsProof.Test262.ArrayHost
