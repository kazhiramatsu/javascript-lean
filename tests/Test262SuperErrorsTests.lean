import Test262SuperErrors
import Test262Reflexivity

/-!
Small synthetic sources and observations for the supported error paths.
No official test text is included.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.SuperErrors
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
set_option Elab.async false
set_option maxHeartbeats 2100000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.SuperErrors.parse
#print axioms JsProof.Test262.SuperErrors.Program.both
#print axioms JsProof.Test262.SuperErrors.Program.strictOnly
#print axioms JsProof.Test262.SuperErrors.Program.sloppy
#print axioms JsProof.Test262.SuperErrors.constructor_check
#print axioms JsProof.Test262.SuperErrors.identity_check
#print axioms JsProof.Test262.SuperErrors.entered
#print axioms JsProof.Test262.SuperErrors.thrown_by_key
#print axioms JsProof.Test262.SuperErrors.expression_step
#print axioms JsProof.Test262.SuperErrors.failure_iff
#print axioms JsProof.Test262.SuperErrors.coerce_object
#print axioms JsProof.Test262.SuperErrors.Stage.evaluated
#print axioms JsProof.Test262.SuperErrors.set_iff
#print axioms JsProof.Test262.SuperErrors.Written.executed
#print axioms JsProof.Test262.SuperErrors.Written.silent
#print axioms JsProof.Test262.SuperErrors.Written.throws
#print axioms JsProof.Test262.SuperErrors.verify_iff
#print axioms JsProof.Test262.SuperErrors.freeze_iff
#print axioms JsProof.Test262.SuperErrors.Freeze.Passed.assignments
#print axioms JsProof.Test262.SuperErrors.first_error
#print axioms JsProof.Test262.SuperErrors.second_error
#print axioms JsProof.Test262.SuperErrors.unbound_iff
#print axioms JsProof.Test262.SuperErrors.access_iff
#print axioms JsProof.Test262.SuperErrors.run_iff
#print axioms JsProof.Test262.SuperErrors.check_iff
#print axioms JsProof.Test262.SuperErrors.Passed.unique
#print axioms JsProof.Test262.SuperErrors.pass
#print axioms JsProof.Test262.SuperErrors.passBoth
#print axioms JsProof.Test262.SuperErrors.passSloppy
#print axioms JsProof.Test262.SuperErrors.passStrict

def accepted (source : String) (mode : Program → Bool) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).any mode
  | _ => false

def checks (ctor : String) :=
  "assert.sameValue(typeof caught,'object','tag');assert.sameValue(caught.constructor," ++ ctor ++ ");"

def probe (heritage attempt ctor : String) :=
  "var caught;class C " ++ heritage ++ "{method(){try{" ++ attempt ++
    ";}catch(err){caught=err;}}}C.prototype.method();" ++ checks ctor

def keyFault (line : String) :=
  "var thrown=new Test262Error();var badToString={toString:function(){throw" ++ line ++
    "thrown;}};var caught;var obj={method(){try{super[badToString];}catch(err){caught=err;}}};" ++
    "obj.method();assert.sameValue(caught,thrown,'same');"

def calledFault :=
  "var thrown=new Test262Error();var caught;function thrower(){throw thrown;}" ++
    "class C{method(){try{super[thrower()];}catch(err){caught=err;}}}" ++
    "C.prototype.method();assert.sameValue(caught,thrown);"

def uninitialized :=
  "var caught;class C extends Object{constructor(){try{super['x'];}catch(err){caught=err;}}}" ++
    "try{new C();}catch(_){}" ++ checks "ReferenceError"

def frozen :=
  "var caught;var obj={method(){super.x=4;Object.freeze(obj);try{super['y']=6;}" ++
    "catch(err){caught=err;}}};obj.method();" ++ checks "TypeError"

def silent :=
  "var obj={method(){super['x']=2;Object.freeze(obj);super.y=4;}};obj.method();" ++
    "assert(Object.prototype.hasOwnProperty.call(obj,'x'));assert(!Object.prototype.hasOwnProperty.call(obj,'y'));"

theorem null_cls : accepted (probe "extends null" "super.x" "TypeError") Program.both = true := by kernel_rfl
theorem null_obj : accepted ("var caught;var obj={method(){try{super['x'];}catch(err){caught=err;}}};" ++
    "Object.setPrototypeOf(obj,null);obj.method();" ++ checks "TypeError") Program.both = true := by kernel_rfl
theorem missing_ref : accepted (probe "" "super[test262unresolvable]" "ReferenceError")
    Program.both = true := by kernel_rfl
theorem wrong_constructor : accepted (probe "" "super[test262unresolvable]" "TypeError")
    Program.both = false := by kernel_rfl
theorem outer : accepted uninitialized Program.both = true := by kernel_rfl
theorem thrown : accepted calledFault Program.both = true := by kernel_rfl
theorem converted : accepted (keyFault " ") Program.both = true := by kernel_rfl
theorem broken_throw : accepted (keyFault "/*\n*/") Program.both = false := by kernel_rfl
theorem closed_cls : accepted ("var caught;class C{method(){super.x=3;Object.freeze(C.prototype);" ++
    "try{super.y=5;}catch(err){caught=err;}}}C.prototype.method();" ++ checks "TypeError")
    Program.both = true := by kernel_rfl
theorem strict_object : accepted frozen Program.strictOnly = true := by kernel_rfl
theorem silent_object : accepted silent Program.sloppy = true := by kernel_rfl
theorem tail_rejected : accepted (silent ++ "void 0;") Program.sloppy = false := by kernel_rfl
end JsProof.Test262.SuperErrors
