import Test262ArrayPrimitive
import Test262Reflexivity

/-!
Synthetic method order, throw identity, signed zero, insertion
of semicolons and independent heap traces.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayPrimitive
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take text datum word number Reader)
open IteratorCopy.Read (endAssertion)
open Assign (lengthKey indexKey)
open Assignments (ascii)
open Arrays

set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.ArrayPrimitive.lexAll
#print axioms JsProof.Test262.ArrayPrimitive.parse
#print axioms JsProof.Test262.ArrayPrimitive.verify
#print axioms JsProof.Test262.ArrayPrimitive.Read.same_line
#print axioms JsProof.Test262.ArrayPrimitive.Read.no_newline
#print axioms JsProof.Test262.ArrayPrimitive.object_fresh
#print axioms JsProof.Test262.ArrayPrimitive.inherited_tag
#print axioms JsProof.Test262.ArrayPrimitive.inherited_value
#print axioms JsProof.Test262.ArrayPrimitive.dispatch_receiver
#print axioms JsProof.Test262.ArrayPrimitive.decimal_key
#print axioms JsProof.Test262.ArrayPrimitive.no_exotic
#print axioms JsProof.Test262.ArrayPrimitive.preferred_string
#print axioms JsProof.Test262.ArrayPrimitive.preferred_number
#print axioms JsProof.Test262.ArrayPrimitive.write_iff
#print axioms JsProof.Test262.ArrayPrimitive.Written.created
#print axioms JsProof.Test262.ArrayPrimitive.put_iff
#print axioms JsProof.Test262.ArrayPrimitive.fetch_iff
#print axioms JsProof.Test262.ArrayPrimitive.stopped
#print axioms JsProof.Test262.ArrayPrimitive.assign_iff
#print axioms JsProof.Test262.ArrayPrimitive.Assigned.each_mode
#print axioms JsProof.Test262.ArrayPrimitive.Assigned.both
#print axioms JsProof.Test262.ArrayPrimitive.failed_call
#print axioms JsProof.Test262.ArrayPrimitive.execute_iff
#print axioms JsProof.Test262.ArrayPrimitive.own_read
#print axioms JsProof.Test262.ArrayPrimitive.observed_iff
#print axioms JsProof.Test262.ArrayPrimitive.check_iff
#print axioms JsProof.Test262.ArrayPrimitive.caught_before_diagnostic
#print axioms JsProof.Test262.ArrayPrimitive.normal_before_catch
#print axioms JsProof.Test262.ArrayPrimitive.verify_iff
#print axioms JsProof.Test262.ArrayPrimitive.length_assignment
#print axioms JsProof.Test262.ArrayPrimitive.passBoth

def sample (s : String) (helper : Bool) :=
  match lexAll s with
  | .ok ts => (parse ts).any (verify helper)
  | _ => false

theorem key_order : sample "var x=[];var object={valueOf:function(){return 7},toString:function(){return 3}}\nx[object]=17;assert.sameValue(x[3],17,'index');\nx=[];var object={valueOf:function(){return 6}};x[object]=-0;assert.sameValue(x[\"[object Object]\"],-0);" false = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayPrimitive.key_order

theorem twice : sample "var x=[];x.length={valueOf:function(){return 7},toString:function(){return 3}}\nassert.sameValue(x.length,7);try{x=[];x.length={valueOf:function(){return 4},toString:function(){throw \"unused\"}};assert.sameValue(x.length,4);}catch(e){assert.notSameValue(e,\"unused\",\"test\");}" false = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayPrimitive.twice

theorem throw_text : sample "try{var x=[];var object={valueOf:function(){return 4},toString:function(){throw \"tag\"}};x[object];throw new Test262Error(\"missing\"+(x[object]));}catch(e){assert.sameValue(e,\"tag\");}" false = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayPrimitive.throw_text

theorem type_error : sample "try{var x=[];x.length={valueOf:function(){return {}},toString:function(){return {}}};x.length;throw new Test262Error(\"missing\"+(x.length));}catch(e){assert.sameValue(e instanceof TypeError,true);}" false = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayPrimitive.type_error

theorem wrong_order : sample "var x=[];x.length={valueOf:function(){return 1},toString:function(){return 9}};assert.sameValue(x.length,9);" false = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayPrimitive.wrong_order

theorem same_line : sample "var x=[];x.length={valueOf:function(){return 1}} assert.sameValue(x.length,1);" false = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayPrimitive.same_line

theorem newline_after_return : sample "var x=[];x.length={valueOf:function(){return/*\n*/1}};assert.sameValue(x.length,1);" false = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayPrimitive.newline_after_return

def trace (m : Methods) (a : Operation) := (execute m a).map (·.2.extra)

theorem double_fallback :
    trace ⟨some .object,some (.nat 5)⟩ .assignLength = some [.number,.string,.number,.string] := by
  kernel_rfl
#print axioms JsProof.Test262.ArrayPrimitive.double_fallback

theorem second_key :
    trace ⟨some (.nat 7),some .object⟩ (.assignKey .undef) = some [.string,.number] := by
  kernel_rfl
#print axioms JsProof.Test262.ArrayPrimitive.second_key

theorem inherited_number :
    trace ⟨none,some (.nat 6)⟩ .assignLength =
      some [.inheritedNumber,.string,.inheritedNumber,.string] := by
  kernel_rfl
#print axioms JsProof.Test262.ArrayPrimitive.inherited_number

theorem text_not_a_type_error :
    (Trial.mk ⟨none,some (.fail (ascii "TypeError"))⟩ .readKey .typeError).check = false := by
  kernel_rfl
#print axioms JsProof.Test262.ArrayPrimitive.text_not_a_type_error
end JsProof.Test262.ArrayPrimitive
