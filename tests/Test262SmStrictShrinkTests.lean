import Test262SmStrictShrink
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.SmStrictShrink.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved

example : inspect "var out={};\nfunction arr(){return Object.defineProperty([8,7,4,9,3],1,{configurable:false});}\nfunction nonStrict1(out){var a=out.array=arr();a.length=0;}\nfunction strict1(out){'use strict';var a=out.array=arr();a.length=1;return a;}\nout.array=null;nonStrict1(out);\nassert.compareArray(out.array,[8,7]);\nout.array=null;assert.throws(TypeError,function(){strict1(out);});\nassert.compareArray(out.array,[8,7]);" = some true := by kernel_rfl
example : inspect "var out={};\nfunction arr(){return Object.defineProperty([8,7,4,9,3],1,{configurable:false});}\nfunction nonStrict1(out){var a=out.array=arr();a.length=0;}\nfunction strict1(out){'use strict';var a=out.array=arr();a.length=1;}\nout.array=null;nonStrict1(out);\nassert.compareArray(out.array,[8,7]);\nout.array=null;assert.throws(TypeError,function(){strict1(out);});\nassert.compareArray(out.array,[8,7]);" = some true := by kernel_rfl
example : inspect "var out={};\nfunction arr(){return Object.defineProperty([8,7,4,9,3],1,{configurable:false});}\nfunction nonStrict1(out){var a=out.array=arr();a.length=0;}\nfunction strict1(out){'use strict';var a=out.array=arr();a.length=2;return a;}\nout.array=null;nonStrict1(out);\nassert.compareArray(out.array,[8,7]);\nout.array=null;assert.throws(TypeError,function(){strict1(out);});\nassert.compareArray(out.array,[8,7]);" = some false := by kernel_rfl
example : inspect "var out={};\nfunction arr(){return Object.defineProperty([8,7,4,9,3],1,{configurable:false});}\nfunction nonStrict1(out){var a=out.array=arr();a.length=3;}\nfunction strict1(out){'use strict';var a=out.array=arr();a.length=1;return a;}\nout.array=null;nonStrict1(out);\nassert.compareArray(out.array,[8,7]);\nout.array=null;assert.throws(TypeError,function(){strict1(out);});\nassert.compareArray(out.array,[8,7]);" = some false := by kernel_rfl
example : inspect "var out={};\nfunction arr(){return Object.defineProperty([8,7,4,9,3],1,{configurable:false});}\nfunction nonStrict1(out){var a=out.array=arr();a.length=0;}\nfunction strict1(out){'use strict';var a=out.array=arr();a.length=1;return a;}\nout.array=null;nonStrict1(out);\nassert.compareArray(out.array,[8,8]);\nout.array=null;assert.throws(TypeError,function(){strict1(out);});\nassert.compareArray(out.array,[8,7]);" = some false := by kernel_rfl
example : inspect "var out={};\nfunction arr(){return Object.defineProperty([8,7,4,9,3],1,{configurable:false});}\nfunction nonStrict1(out){var a=out.array=arr();a.length=0;}\nfunction strict1(out){'use strict';var a=out.array=arr();a.length=1;return a;}\nout.array=null;nonStrict1(out);\nassert.compareArray(out.array,[8,7,4]);\nout.array=null;assert.throws(TypeError,function(){strict1(out);});\nassert.compareArray(out.array,[8,7]);" = some false := by kernel_rfl
example : inspect "var out={};\nfunction arr(){return Object.defineProperty([8,7,4,9,3],1,{writable:false});}\nfunction nonStrict1(out){var a=out.array=arr();a.length=0;}\nfunction strict1(out){'use strict';var a=out.array=arr();a.length=1;return a;}\nout.array=null;nonStrict1(out);\nassert.compareArray(out.array,[8,7]);\nout.array=null;assert.throws(TypeError,function(){strict1(out);});\nassert.compareArray(out.array,[8,7]);" = some false := by kernel_rfl
example : inspect "var out={};\nfunction arr(){return Object.defineProperty([8,7,4,9,3],1,{configurable:false});}\nfunction nonStrict1(out){var a=out.array=arr();a.length=0;}\nfunction strict1(out){'use\\x20strict';var a=out.array=arr();a.length=1;return a;}\nout.array=null;nonStrict1(out);\nassert.compareArray(out.array,[8,7]);\nout.array=null;assert.throws(TypeError,function(){strict1(out);});\nassert.compareArray(out.array,[8,7]);" = none := by kernel_rfl
example : inspect "var out={};\nfunction arr(){return Object.defineProperty([8,7,4,9,3],1,{configurable:false});}\nfunction nonStrict1(out){\"use strict\";var a=out.array=arr();a.length=0;}\nfunction strict1(out){'use strict';var a=out.array=arr();a.length=1;return a;}\nout.array=null;nonStrict1(out);\nassert.compareArray(out.array,[8,7]);\nout.array=null;assert.throws(TypeError,function(){strict1(out);});\nassert.compareArray(out.array,[8,7]);" = none := by kernel_rfl
example : inspect "var out={};\nfunction arr(){return Object.defineProperty([8,7,4,9,3],1,{configurable:false});}\nfunction nonStrict1(out){var a=out.other=arr();a.length=0;}\nfunction strict1(out){'use strict';var a=out.array=arr();a.length=1;return a;}\nout.array=null;nonStrict1(out);\nassert.compareArray(out.array,[8,7]);\nout.array=null;assert.throws(TypeError,function(){strict1(out);});\nassert.compareArray(out.array,[8,7]);" = none := by kernel_rfl
example : inspect "var out={};\nfunction arr(){return Object.defineProperty([8,7,4,9,3],1,{configurable:false});}\nfunction nonStrict1(out){var a=out.array=arr();a.length=0;}\nfunction strict1(out){'use strict';var a=out.array=arr();a.length=1;return a;}\nout.array=null;nonStrict1(out);\nassert.compareArray(out.array,[8,7]);\nout.array=null;assert.throws(RangeError,function(){strict1(out);});\nassert.compareArray(out.array,[8,7]);" = none := by kernel_rfl
example : inspect "var out={};\nfunction arr(){return Object.defineProperty([8,7,4,9,3],1,{configurable:false});}\nfunction nonStrict1(out){var a=out.array=arr();return a;a.length=0;}\nfunction strict1(out){'use strict';var a=out.array=arr();a.length=1;return a;}\nout.array=null;nonStrict1(out);\nassert.compareArray(out.array,[8,7]);\nout.array=null;assert.throws(TypeError,function(){strict1(out);});\nassert.compareArray(out.array,[8,7]);" = none := by kernel_rfl
example : inspect "var out={};\nfunction arr(){return Object.defineProperty([8,7,4,9,3],1,{configurable:false});}\nfunction nonStrict1(out){var a=out.array=arr();a.length=0;}\nfunction strict1(out){'use strict';var a=out.array=arr();a.length=1;return a;}\nout.array=null;nonStrict1(out);\nassert.compareArray(out.array,[8,7]);\nout.array=null;assert.throws(TypeError,function(){strict1({});});\nassert.compareArray(out.array,[8,7]);" = none := by kernel_rfl

end JsProof.Test262.SmStrictShrink.Tests

#print axioms JsProof.Test262.SmStrictShrink.Attempt
#print axioms JsProof.Test262.SmStrictShrink.Program
#print axioms JsProof.Test262.SmStrictShrink.lex
#print axioms JsProof.Test262.SmStrictShrink.slot
#print axioms JsProof.Test262.SmStrictShrink.define
#print axioms JsProof.Test262.SmStrictShrink.call
#print axioms JsProof.Test262.SmStrictShrink.method
#print axioms JsProof.Test262.SmStrictShrink.clear
#print axioms JsProof.Test262.SmStrictShrink.compare
#print axioms JsProof.Test262.SmStrictShrink.parse
#print axioms JsProof.Test262.SmStrictShrink.arrayPrototype
#print axioms JsProof.Test262.SmStrictShrink.start
#print axioms JsProof.Test262.SmStrictShrink.out
#print axioms JsProof.Test262.SmStrictShrink.initial
#print axioms JsProof.Test262.SmStrictShrink.field
#print axioms JsProof.Test262.SmStrictShrink.literal
#print axioms JsProof.Test262.SmStrictShrink.assign
#print axioms JsProof.Test262.SmStrictShrink.assigned
#print axioms JsProof.Test262.SmStrictShrink.Change
#print axioms JsProof.Test262.SmStrictShrink.update
#print axioms JsProof.Test262.SmStrictShrink.Updated
#print axioms JsProof.Test262.SmStrictShrink.updated
#print axioms JsProof.Test262.SmStrictShrink.Updated.both
#print axioms JsProof.Test262.SmStrictShrink.Updated.retained
#print axioms JsProof.Test262.SmStrictShrink.Returned
#print axioms JsProof.Test262.SmStrictShrink.Ended
#print axioms JsProof.Test262.SmStrictShrink.afterAssignment
#print axioms JsProof.Test262.SmStrictShrink.Updated.returns
#print axioms JsProof.Test262.SmStrictShrink.return_skipped
#print axioms JsProof.Test262.SmStrictShrink.throwType
#print axioms JsProof.Test262.SmStrictShrink.handler
#print axioms JsProof.Test262.SmStrictShrink.catches
#print axioms JsProof.Test262.SmStrictShrink.Caught
#print axioms JsProof.Test262.SmStrictShrink.caught
#print axioms JsProof.Test262.SmStrictShrink.inspect
#print axioms JsProof.Test262.SmStrictShrink.Compared
#print axioms JsProof.Test262.SmStrictShrink.compared
#print axioms JsProof.Test262.SmStrictShrink.Trace
#print axioms JsProof.Test262.SmStrictShrink.run
#print axioms JsProof.Test262.SmStrictShrink.Sequence
#print axioms JsProof.Test262.SmStrictShrink.sequence
#print axioms JsProof.Test262.SmStrictShrink.approved
#print axioms JsProof.Test262.SmStrictShrink.Runs
#print axioms JsProof.Test262.SmStrictShrink.approved_iff
#print axioms JsProof.Test262.SmStrictShrink.assignments
#print axioms JsProof.Test262.SmStrictShrink.Pass
#print axioms JsProof.Test262.SmStrictShrink.verified
#print axioms JsProof.Test262.SmStrictShrink.Pass.replay
