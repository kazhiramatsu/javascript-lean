import Test262TemporalRelativeShape
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TemporalRelativeShape.Examples
open Objects.Temporal

def accepts (s : String) := ((lexAll s).toOption.bind parse).any check

example : accepts "const d=new Temporal.Duration(0,0,1);assert.throws(TypeError,()=>d.round({largestUnit:\"days\",relativeTo:{year:2003,month:1}}),\"incomplete\");assert.throws(TypeError,()=>d.round({largestUnit:\"days\",relativeTo:{year:2023,day:19}}),\"incomplete\");" = true := by kernel_rfl
example : accepts "const d=new Temporal.Duration(0,0,1);assert.throws(TypeError,()=>d.total({unit:\"days\",relativeTo:{}}),\"incomplete\");assert.throws(TypeError,()=>d.total({unit:\"days\",relativeTo:{day:2,years:2000,month:4}}),\"incomplete\");" = true := by kernel_rfl
example : accepts "const d=new Temporal.Duration(0,0,1);const duration=new Temporal.Duration(3);assert.throws(TypeError,()=>Temporal.Duration.compare(d,duration,{relativeTo:{month:8,day:12}}),\"incomplete\");" = true := by kernel_rfl
example : accepts "const d=new Temporal.Duration(0,0,1);const numbers=[7,-5,255,];for (const relativeTo of numbers){assert.throws(TypeError,()=>d.total({unit:\"days\",relativeTo}),`bad ${relativeTo}`);}" = true := by kernel_rfl
example : accepts "const d=new Temporal.Duration(0,0,1);const numbers=[7,-5,255,];for (const relativeTo of numbers){assert.throws(TypeError,()=>d.round({largestUnit:\"days\",relativeTo}),`bad ${relativeTo}`);}" = true := by kernel_rfl
example : accepts "const d=new Temporal.Duration(0,0,1);assert.throws(TypeError,()=>d.round({largestUnit:\"days\",relativeTo:{day:1,month:6,year:2002}}),\"incomplete\");" = false := by kernel_rfl
example : accepts "const d=new Temporal.Duration(0,0,1);assert.throws(TypeError,()=>d.total({unit:\"days\",relativeTo:{month:0}}),\"incomplete\");" = false := by kernel_rfl
example : accepts "const d=new Temporal.Duration(0,0,1);assert.throws(TypeError,()=>d.total({unit:\"days\",relativeTo:{day:-7}}),\"incomplete\");" = false := by kernel_rfl
example : accepts "const d=new Temporal.Duration(0,0,1);assert.throws(TypeError,()=>d.total({unit:\"days\",relativeTo:{month:7,day:1,month:4}}),\"incomplete\");" = false := by kernel_rfl
example : accepts "const d=new Temporal.Duration(0,0,1);assert.throws(TypeError,()=>d.total({unit:\"days\",relativeTo:{calendar:'gregory'}}),\"incomplete\");" = false := by kernel_rfl
example : accepts "const d=new Temporal.Duration(0,0,1);const duration=new Temporal.Duration(3);assert.throws(TypeError,()=>Temporal.Duration.compare(duration,d,{relativeTo:{month:8,day:12}}),\"incomplete\");" = false := by kernel_rfl
example : accepts "const d=new Temporal.Duration(0,0,1);assert.throws(RangeError,()=>d.round({largestUnit:\"days\",relativeTo:{year:2003,month:1}}),\"incomplete\");assert.throws(TypeError,()=>d.round({largestUnit:\"days\",relativeTo:{year:2023,day:19}}),\"incomplete\");" = false := by kernel_rfl
example : accepts "const d=new Temporal.Duration(0,0,1);assert.throws(TypeError,()=>d.round({largestUnit:\"millennia\",relativeTo:{year:2003,month:1}}),\"incomplete\");assert.throws(TypeError,()=>d.round({largestUnit:\"days\",relativeTo:{year:2023,day:19}}),\"incomplete\");" = false := by kernel_rfl
example : accepts "const d=new Temporal.Duration(0,0,1);const numbers=[];for (const relativeTo of numbers){assert.throws(TypeError,()=>d.total({unit:\"days\",relativeTo}),`bad ${relativeTo}`);}" = false := by kernel_rfl
example : accepts "const d=new Temporal.Duration(0,0,1);const numbers=[7,-5,2n,];for (const relativeTo of numbers){assert.throws(TypeError,()=>d.total({unit:\"days\",relativeTo}),`bad ${relativeTo}`);}" = false := by kernel_rfl
example : accepts "const d=new Temporal.Duration(0,0,1);const numbers=[7,-5,255,];for (const relativeTo of numbers){assert.throws(TypeError,()=>d.total({unit:\"days\",relativeTo}),`bad ${other}`);}" = false := by kernel_rfl
example : accepts "const d=new Temporal.Duration(0,0,1);const numbers=[7,-0,255,];for (const relativeTo of numbers){assert.throws(TypeError,()=>d.total({unit:\"days\",relativeTo}),`bad ${relativeTo}`);}" = false := by kernel_rfl
example : accepts "const d=new Temporal.Duration(0,0,1);const numbers=[7,-5,255,];for (const relativeTo of numbers){assert.throws(TypeError,()=>d.total({unit:\"days\",relativeTo:1}),`bad ${relativeTo}`);}" = false := by kernel_rfl

example : absent [(.day,.int 4),(.year,.int 2010),(.monthCode,.text [77,48,55])] = false := by kernel_rfl

end JsProof.Test262.TemporalRelativeShape.Examples

#print axioms JsProof.Test262.TemporalRelativeShape.Installed.keep
#print axioms JsProof.Test262.TemporalRelativeShape.exampleHeap
#print axioms JsProof.Test262.TemporalRelativeShape.bindPair
#print axioms JsProof.Test262.TemporalRelativeShape.access
#print axioms JsProof.Test262.TemporalRelativeShape.call
#print axioms JsProof.Test262.TemporalRelativeShape.sorted
#print axioms JsProof.Test262.TemporalRelativeShape.skipped
#print axioms JsProof.Test262.TemporalRelativeShape.missing
#print axioms JsProof.Test262.TemporalRelativeShape.conversion
#print axioms JsProof.Test262.TemporalRelativeShape.assertions
#print axioms JsProof.Test262.TemporalRelativeShape.numbers


#print axioms JsProof.Test262.TemporalRelativeShape.allNumbers
#print axioms JsProof.Test262.TemporalRelativeShape.precise
#print axioms JsProof.Test262.TemporalRelativeShape.run
#print axioms JsProof.Test262.TemporalRelativeShape.verified
#print axioms JsProof.Test262.TemporalRelativeShape.prove
