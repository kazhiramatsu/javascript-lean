import Test262TemporalShorthand
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TemporalShorthand.Examples
open Objects.Temporal

def accepts (s : String) := ((lexAll s).toOption.bind parse).any check

example : accepts "const props=[\"roundingIncrement\",\"roundingMode\"];for(const prop of props){Object.defineProperty(Object.prototype,prop,{get(){throw new Test262Error(`Object.prototype.${prop} was looked up`);},configurable:true,});}try{const instance=new Temporal.PlainTime(7,55,3);instance.round(\"hour\");}finally{for(const prop of props){delete Object.prototype[prop];}}" = true := by kernel_rfl
example : accepts "const props=[\"relativeTo\"];for(const prop of props){Object.defineProperty(Object.prototype,prop,{get(){throw new Test262Error(`Object.prototype.${prop} was looked up`);},configurable:true,});}try{const instance=new Temporal.Duration(0,0,0,0,-2,-20);instance.total(\"hour\");}finally{for(const prop of props){delete Object.prototype[prop];}}" = true := by kernel_rfl
example : accepts "const props=[\"roundingIncrement\",\"roundingMode\"];for(const prop of props){Object.defineProperty(Object.prototype,prop,{get(){throw new Test262Error(`Object.prototype.${prop} was looked up`);},configurable:true,});}try{const instance=new Temporal.PlainDateTime(2001,11,2,23,59);instance.round(\"hour\");}finally{for(const prop of props){delete Object.prototype[prop];}}" = true := by kernel_rfl
example : accepts "const props=[\"roundingIncrement\",\"roundingMode\"];for(const prop of props){Object.defineProperty(Object.prototype,prop,{get(){throw new Test262Error(`Object.prototype.${prop} was looked up`);},configurable:true,});}try{const instance=new Temporal.ZonedDateTime(57_654_321n,'UTC');instance.round(\"hour\");}finally{for(const prop of props){delete Object.prototype[prop];}}" = true := by kernel_rfl
example : accepts "const props=[\"relativeTo\",\"roundingMode\",\"roundingIncrement\",\"largestUnit\"];for(const prop of props){Object.defineProperty(Object.prototype,prop,{get(){throw new Test262Error(`Object.prototype.${prop} was looked up`);},configurable:true,});}try{const instance=new Temporal.Duration(0,0,0,0,4,40);instance.round(\"hour\");}finally{for(const prop of props){delete Object.prototype[prop];}}" = true := by kernel_rfl
example : accepts "const props=[\"roundingIncrement\",\"roundingMode\"];for(const prop of props){Object.defineProperty(Object.prototype,prop,{get(){throw new Test262Error(`Object.prototype.${prop} was looked up`);},configurable:true,});}try{const instance=new Temporal.Instant(45_600_001n);instance.round(\"hour\");}finally{for(const prop of props){delete Object.prototype[prop];}}" = true := by kernel_rfl
example : accepts "const props=[\"roundingIncrement\",\"roundingMode\"];for(const prop of props){Object.defineProperty(Object.prototype,prop,{get(){throw\nnew Test262Error(`Object.prototype.${prop} was looked up`);},configurable:true,});}try{const instance=new Temporal.PlainTime(7,55,3);instance.round(\"hour\");}finally{for(const prop of props){delete Object.prototype[prop];}}" = false := by kernel_rfl
example : accepts "const props=[\"roundingIncrement\",\"roundingMode\"];for(const prop of props){Object.defineProperty(Object.prototype,prop,{get(){throw new Test262Error(`Object.prototype.${prop} was looked up`);},configurable:false,});}try{const instance=new Temporal.PlainTime(7,55,3);instance.round(\"hour\");}finally{for(const prop of props){delete Object.prototype[prop];}}" = false := by kernel_rfl
example : accepts "const props=[\"roundingIncrement\",\"roundingMode\"];for(const prop of props){Object.defineProperty(Object.prototype,prop,{get(){throw new Test262Error(`Object.prototype.${prop} was looked up`);},configurable:true,});}try{const instance=new Temporal.PlainTime(7,55,3);instance.round(\"hour\");}finally{for(const prop of props){void Object.prototype[prop];}}" = false := by kernel_rfl
example : accepts "const props=[\"roundingIncrement\",\"roundingMode\"];for(const prop of props){Object.defineProperty(Object.prototype,prop,{get(){throw new Test262Error(`Object.prototype.${prop} was looked up`);},configurable:true,});}try{const instance=new Temporal.PlainTime(7,55,3);instance.round(\"hour\");}finally{for(const prop of props){delete instance[prop];}}" = false := by kernel_rfl
example : accepts "const props=[\"roundingIncrement\",\"roundingMode\"];for(const prop of props){Object.defineProperty(Object.prototype,prop,{get(){throw new Test262Error(`Object.prototype.${prop} was looked up`);},configurable:true,});}try{const instance=new Temporal.PlainTime(7,55,3);instance.round(\"hours\");}finally{for(const prop of props){delete Object.prototype[prop];}}" = false := by kernel_rfl
example : accepts "const props=[\"roundingIncrement\",\"largestUnit\"];for(const prop of props){Object.defineProperty(Object.prototype,prop,{get(){throw new Test262Error(`Object.prototype.${prop} was looked up`);},configurable:true,});}try{const instance=new Temporal.PlainTime(7,55,3);instance.round(\"hour\");}finally{for(const prop of props){delete Object.prototype[prop];}}" = false := by kernel_rfl
example : accepts "const props=[\"roundingMode\",\"roundingMode\"];for(const prop of props){Object.defineProperty(Object.prototype,prop,{get(){throw new Test262Error(`Object.prototype.${prop} was looked up`);},configurable:true,});}try{const instance=new Temporal.PlainTime(7,55,3);instance.round(\"hour\");}finally{for(const prop of props){delete Object.prototype[prop];}}" = false := by kernel_rfl
example : accepts "const props=[\"roundingIncrement\",\"roundingMode\"];for(const prop of props){Object.defineProperty(Object.prototype,prop,{get(){throw new Test262Error(`Object.prototype.${prop} was looked up`);},configurable:true,});}try{const instance=new Temporal.PlainTime(24,0);instance.round(\"hour\");}finally{for(const prop of props){delete Object.prototype[prop];}}" = false := by kernel_rfl
example : accepts "const props=[\"relativeTo\"];for(const prop of props){Object.defineProperty(Object.prototype,prop,{get(){throw new Test262Error(`Object.prototype.${prop} was looked up`);},configurable:true,});}try{const instance=new Temporal.Duration(0,0,0,0,-2,-20);instance.round(\"hour\");}finally{for(const prop of props){delete Object.prototype[prop];}}" = false := by kernel_rfl
example : accepts "const props=[\"unit\"];for(const prop of props){Object.defineProperty(Object.prototype,prop,{get(){throw new Test262Error(`Object.prototype.${prop} was looked up`);},configurable:true,});}try{const instance=new Temporal.Duration(0,0,0,0,-2,-20);instance.total(\"hour\");}finally{for(const prop of props){delete Object.prototype[prop];}}" = false := by kernel_rfl
example : accepts "const props=[\"relativeTo\"];for(const prop of props){Object.defineProperty(Object.prototype,prop,{get(){throw new Test262Error(`Object.prototype.${prop} was looked up`);},configurable:true,});}try{const instance=new Temporal.Duration(0,0,0,1,-2,-20);instance.total(\"hour\");}finally{for(const prop of props){delete Object.prototype[prop];}}" = false := by kernel_rfl
example : accepts "const props=[\"relativeTo\"];for(const prop of props){Object.defineProperty(Object.prototype,prop,{get(){throw new Test262Error(`Object.prototype.${x} was looked up`);},configurable:true,});}try{const instance=new Temporal.Duration(0,0,0,0,-2,-20);instance.total(\"hour\");}finally{for(const prop of props){delete Object.prototype[prop];}}" = false := by kernel_rfl
example : accepts "const props=[\"roundingIncrement\",\"roundingMode\"];for(const prop of props){Object.defineProperty(Object.prototype,prop,{get(){throw new Test262Error(`Object.prototype.${prop} was looked up`);},configurable:true,});}try{const instance=new Temporal.PlainTime(7,55,3);instance.round(\"hour\");}" = false := by kernel_rfl

end JsProof.Test262.TemporalShorthand.Examples

#print axioms JsProof.Test262.TemporalShorthand.literal
#print axioms JsProof.Test262.TemporalShorthand.installed
#print axioms JsProof.Test262.TemporalShorthand.poisoned
#print axioms JsProof.Test262.TemporalShorthand.available
#print axioms JsProof.Test262.TemporalShorthand.armed
#print axioms JsProof.Test262.TemporalShorthand.remove
#print axioms JsProof.Test262.TemporalShorthand.restored
#print axioms JsProof.Test262.TemporalShorthand.Cleans.frame
#print axioms JsProof.Test262.TemporalShorthand.installation
#print axioms JsProof.Test262.TemporalShorthand.deletion
#print axioms JsProof.Test262.TemporalShorthand.initial
#print axioms JsProof.Test262.TemporalShorthand.Iterates.loop
#print axioms JsProof.Test262.TemporalShorthand.Answer.valid
#print axioms JsProof.Test262.TemporalShorthand.answer
#print axioms JsProof.Test262.TemporalShorthand.createdData
#print axioms JsProof.Test262.TemporalShorthand.absent
#print axioms JsProof.Test262.TemporalShorthand.last
#print axioms JsProof.Test262.TemporalShorthand.observed
#print axioms JsProof.Test262.TemporalShorthand.deliver
#print axioms JsProof.Test262.TemporalShorthand.called
#print axioms JsProof.Test262.TemporalShorthand.verified

#print axioms JsProof.Test262.TemporalShorthand.prove
