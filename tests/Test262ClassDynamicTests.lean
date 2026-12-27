import Test262ClassDynamic
import Test262Reflexivity

/-!
Synthetic grammar and semantic controls. All positive and negative
checks use kernel reduction on examples independent of the upstream suite.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassDynamic
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
set_option Elab.async false
set_option maxHeartbeats 2800000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.ClassDynamic.parse
#print axioms JsProof.Test262.ClassDynamic.Program.both
#print axioms JsProof.Test262.ClassDynamic.Program.helpers
#print axioms JsProof.Test262.ClassDynamic.Inner.parse_iff
#print axioms JsProof.Test262.ClassDynamic.kept
#print axioms JsProof.Test262.ClassDynamic.discovery
#print axioms JsProof.Test262.ClassDynamic.constructor
#print axioms JsProof.Test262.ClassDynamic.defined_iff
#print axioms JsProof.Test262.ClassDynamic.Defined.own_target
#print axioms JsProof.Test262.ClassDynamic.allocate_iff
#print axioms JsProof.Test262.ClassDynamic.create_iff
#print axioms JsProof.Test262.ClassDynamic.Allocated.objects
#print axioms JsProof.Test262.ClassDynamic.shape
#print axioms JsProof.Test262.ClassDynamic.prototype_difference
#print axioms JsProof.Test262.ClassDynamic.Allocated.complete
#print axioms JsProof.Test262.ClassDynamic.Allocated.metadata
#print axioms JsProof.Test262.ClassDynamic.Created.metadata
#print axioms JsProof.Test262.ClassDynamic.unbound
#print axioms JsProof.Test262.ClassDynamic.before_iff
#print axioms JsProof.Test262.ClassDynamic.constructed_iff
#print axioms JsProof.Test262.ClassDynamic.Constructed.new_target
#print axioms JsProof.Test262.ClassDynamic.verified_iff
#print axioms JsProof.Test262.ClassDynamic.inspect_iff
#print axioms JsProof.Test262.ClassDynamic.inherits_iff
#print axioms JsProof.Test262.ClassDynamic.multiply_iff
#print axioms JsProof.Test262.ClassDynamic.apply_iff
#print axioms JsProof.Test262.ClassDynamic.call_iff
#print axioms JsProof.Test262.ClassDynamic.begin_iff
#print axioms JsProof.Test262.ClassDynamic.emits_iff
#print axioms JsProof.Test262.ClassDynamic.resume_iff
#print axioms JsProof.Test262.ClassDynamic.output_value
#print axioms JsProof.Test262.ClassDynamic.steps_iff
#print axioms JsProof.Test262.ClassDynamic.Resumed.exact
#print axioms JsProof.Test262.ClassDynamic.Steps.yields
#print axioms JsProof.Test262.ClassDynamic.observed_iff
#print axioms JsProof.Test262.ClassDynamic.run_iff
#print axioms JsProof.Test262.ClassDynamic.accept_iff
#print axioms JsProof.Test262.ClassDynamic.passBoth

def accepted (helpers : Bool) (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).any (Program.accept helpers)
  | _ => false

def constructorRef :=
  "var GeneratorFunction=Object.getPrototypeOf(function*(){}).constructor;"

def dynamic (gen : Bool) (args : String) :=
  let parent := if gen then "GeneratorFunction" else "Function"
  (if gen then constructorRef else "") ++ "class Fn extends " ++ parent ++
    "{}var gfn=new Fn(" ++ args ++ ");"

def inspectField (gen : Bool) (label value writable : String) :=
  dynamic gen "'x,y','return x+y;'" ++
    "verifyProperty(gfn,'" ++ label ++ "',{value:" ++ value ++ ",writable:" ++ writable ++
    ",enumerable:false,configurable:true});"

def inspectProto (expected : String) :=
  dynamic true "';'" ++
    "assert.sameValue(Object.keys(gfn.prototype).length,0);" ++
    "assert.sameValue(gfn.prototype.hasOwnProperty('constructor')," ++ expected ++ ");" ++
    "verifyProperty(gfn,'prototype',{writable:true,enumerable:false,configurable:false});"

def ordinaryCall (args result : String) :=
  dynamic false args ++ "assert.sameValue(gfn(7)," ++ result ++ ");"

def yields (first second : String) :=
  dynamic true "'p','yield p; yield p*3'" ++ "var iter=gfn(9);" ++
    "assert.sameValue(iter.next().value," ++ first ++ ");" ++
    "assert.sameValue(iter.next().value," ++ second ++ ");"

def classes (error : String) := constructorRef ++
  "class GFn1 extends GeneratorFunction{constructor(){}}" ++
  "assert.throws(" ++ error ++ ",function(){new GFn1();});" ++
  "class GFn2 extends GeneratorFunction{constructor(){super();}}" ++
  "var fn=new GFn2();assert(fn instanceof GeneratorFunction);"

theorem length : accepted true (inspectField true "length" "2" "false") = true := by kernel_rfl
theorem name : accepted true (inspectField false "name" "'anonymous'" "false") = true := by kernel_rfl
theorem wrong_length : accepted true (inspectField true "length" "1" "false") = false := by kernel_rfl
theorem writable : accepted true (inspectField false "name" "'anonymous'" "true") = false := by kernel_rfl
theorem helper : accepted false (inspectField true "length" "2" "false") = false := by kernel_rfl
theorem prototype_ok : accepted true (inspectProto "false") = true := by kernel_rfl
theorem backlink : accepted true (inspectProto "true") = false := by kernel_rfl
theorem multiplication : accepted false (ordinaryCall "'p','return p*5'" "35") = true := by kernel_rfl
theorem addition : accepted false (ordinaryCall "'p','return p+p'" "14") = true := by kernel_rfl
theorem wrong_result : accepted false (ordinaryCall "'p','return p*5'" "36") = false := by kernel_rfl
theorem malformed : accepted false (ordinaryCall "'p/*','*/return p*5'" "35") = false := by kernel_rfl
theorem split_return : accepted false (ordinaryCall "'x','return\\nx*5'" "35") = false := by kernel_rfl
theorem escaped_name : accepted false (ordinaryCall "'x','return \\\\u0078*5'" "35") = false := by kernel_rfl
theorem user_generator : accepted false (yields "9" "27") = true := by kernel_rfl
theorem twice : accepted false (yields "9" "9") = false := by kernel_rfl
theorem swapped : accepted false (yields "27" "9") = false := by kernel_rfl
theorem surplus : accepted false (yields "9" "27" ++ "iter.next();") = false := by kernel_rfl
theorem with_super : accepted false (classes "ReferenceError") = true := by kernel_rfl
theorem wrong_reason : accepted false (classes "TypeError") = false := by kernel_rfl
theorem parameter_parts : accepted true (dynamic true "'q','p','return q + p'" ++
    "verifyProperty(gfn,'length',{value:2,writable:false,enumerable:false,configurable:true,});")
    = true := by kernel_rfl
theorem missing_formal : accepted false (ordinaryCall "'x','return q*5'" "35") = false :=
  by kernel_rfl
theorem same_boundary : accepted true (dynamic false "'q','p','return q + p'" ++
    "verifyProperty(gfn,'name',{value:'anonymous',writable:false,enumerable:false,configurable:true,});")
    = true := by kernel_rfl
end JsProof.Test262.ClassDynamic
