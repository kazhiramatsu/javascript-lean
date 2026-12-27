import Test262ForOfArguments
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 42000
set_option maxHeartbeats 6000000

namespace JsProof.Test262.ForOf.Arguments.Tests

def accepted (src : String) : Bool :=
  match lex src with
  | .ok ts => match read ts with
    | some tasks => check tasks
    | none => false
  | .error _ => false



def comparisonCode :=
  "assert.sameValue(value,expected[i],'argument at index '+i);i++;"

def rotated (directive ys : String) :=
  "var expected=[" ++ ys ++ "];var i=0;(function(a,b,c){" ++ directive ++
  "for(var value of arguments){a=b;b=c;c=i;" ++ comparisonCode ++ "}}(8,5,9));" ++
  "assert.sameValue(i,3,'Visits all arguments');"

def mutating (op last : String) :=
  "var expected=[6," ++ last ++ "];var i=0;(function(){'use strict';" ++
  "for(var value of arguments){" ++ comparisonCode ++ "arguments[i]" ++ op ++ "2;" ++
  "}}(6,4));assert.sameValue(i,2,'Visits all arguments');"

example : accepted (rotated "" "8,9,1") = true := by kernel_rfl
example : accepted (mutating "*=" "8") = true := by kernel_rfl

example : accepted (rotated "'use strict';" "8,5,9") = true := by kernel_rfl
example : accepted (rotated "'use strict';" "8,9,1") = false := by kernel_rfl
example : accepted (rotated "" "8,5,9") = false := by kernel_rfl
example : accepted (rotated "'use\\x20strict';" "8,5,9") = false := by kernel_rfl
example : accepted (rotated "'use strict';x++;" "8,5,9") = false := by kernel_rfl
example : accepted (rotated "" "8,9") = false := by kernel_rfl
example : accepted (rotated "" "8,9,1" ++ "x;") = false := by kernel_rfl
example : accepted (mutating "* =" "8") = false := by kernel_rfl
example : accepted (mutating "*/**/=" "8") = false := by kernel_rfl
example : accepted (mutating "*=" "4") = false := by kernel_rfl

def direct (msg : String) :=
  "var i=0;(function(){for(var value of arguments){" ++
  "assert.sameValue(value,arguments[i],'argument at index '+i);i++;}}(NaN,'x'));" ++
  "assert.sameValue(i,2,'" ++ msg ++ "');"
example : accepted (direct "Visits all arguments") = true := by kernel_rfl
example : accepted (direct "Visits") = false := by kernel_rfl


end JsProof.Test262.ForOf.Arguments.Tests

#print axioms JsProof.Test262.ForOf.Arguments.Atom
#print axioms JsProof.Test262.ForOf.Arguments.Binding
#print axioms JsProof.Test262.ForOf.Arguments.num
#print axioms JsProof.Test262.ForOf.Arguments.lookup
#print axioms JsProof.Test262.ForOf.Arguments.write
#print axioms JsProof.Test262.ForOf.Arguments.write_length
#print axioms JsProof.Test262.ForOf.Arguments.read_write
#print axioms JsProof.Test262.ForOf.Arguments.read_actual
#print axioms JsProof.Test262.ForOf.Arguments.Triple
#print axioms JsProof.Test262.ForOf.Arguments.triple
#print axioms JsProof.Test262.ForOf.Arguments.Frame
#print axioms JsProof.Test262.ForOf.Arguments.initial
#print axioms JsProof.Test262.ForOf.Arguments.Frame.Length
#print axioms JsProof.Test262.ForOf.Arguments.initial_length
#print axioms JsProof.Test262.ForOf.Arguments.putLinked
#print axioms JsProof.Test262.ForOf.Arguments.linked_effect
#print axioms JsProof.Test262.ForOf.Arguments.linked_length
#print axioms JsProof.Test262.ForOf.Arguments.rotate
#print axioms JsProof.Test262.ForOf.Arguments.rotate_length
#print axioms JsProof.Test262.ForOf.Arguments.unmapped
#print axioms JsProof.Test262.ForOf.Arguments.mapped
#print axioms JsProof.Test262.ForOf.Arguments.nan
#print axioms JsProof.Test262.ForOf.Arguments.twice
#print axioms JsProof.Test262.ForOf.Arguments.exact_product
#print axioms JsProof.Test262.ForOf.Arguments.doubleAt
#print axioms JsProof.Test262.ForOf.Arguments.doubled
#print axioms JsProof.Test262.ForOf.Arguments.past_end
#print axioms JsProof.Test262.ForOf.Arguments.Call
#print axioms JsProof.Test262.ForOf.Arguments.Program
#print axioms JsProof.Test262.ForOf.Arguments.Call.actuals
#print axioms JsProof.Test262.ForOf.Arguments.Call.formals
#print axioms JsProof.Test262.ForOf.Arguments.Program.begin
#print axioms JsProof.Test262.ForOf.Arguments.before
#print axioms JsProof.Test262.ForOf.Arguments.expected
#print axioms JsProof.Test262.ForOf.Arguments.after
#print axioms JsProof.Test262.ForOf.Arguments.Visit
#print axioms JsProof.Test262.ForOf.Arguments.Visit.ok
#print axioms JsProof.Test262.ForOf.Arguments.visit
#print axioms JsProof.Test262.ForOf.Arguments.Visited
#print axioms JsProof.Test262.ForOf.Arguments.visited_iff
#print axioms JsProof.Test262.ForOf.Arguments.before_length
#print axioms JsProof.Test262.ForOf.Arguments.after_length
#print axioms JsProof.Test262.ForOf.Arguments.Visited.length
#print axioms JsProof.Test262.ForOf.Arguments.run
#print axioms JsProof.Test262.ForOf.Arguments.Walk
#print axioms JsProof.Test262.ForOf.Arguments.run_sound
#print axioms JsProof.Test262.ForOf.Arguments.Walk.complete
#print axioms JsProof.Test262.ForOf.Arguments.execute
#print axioms JsProof.Test262.ForOf.Arguments.History
#print axioms JsProof.Test262.ForOf.Arguments.history_iff
#print axioms JsProof.Test262.ForOf.Arguments.History.unique
#print axioms JsProof.Test262.ForOf.Arguments.exampleCall
#print axioms JsProof.Test262.ForOf.Arguments.finalFrame
#print axioms JsProof.Test262.ForOf.Arguments.aliasing_sloppy
#print axioms JsProof.Test262.ForOf.Arguments.aliasing_strict
#print axioms JsProof.Test262.ForOf.Arguments.final_parameters
#print axioms JsProof.Test262.ForOf.Arguments.initial_preserved
#print axioms JsProof.Test262.ForOf.Arguments.indices_mapped
#print axioms JsProof.Test262.ForOf.Arguments.check
#print axioms JsProof.Test262.ForOf.Arguments.Proven
#print axioms JsProof.Test262.ForOf.Arguments.check_iff
#print axioms JsProof.Test262.ForOf.Arguments.Proven.exact
#print axioms JsProof.Test262.ForOf.Arguments.three_iff
#print axioms JsProof.Test262.ForOf.Arguments.sloppy_iff
#print axioms JsProof.Test262.ForOf.Arguments.strict_iff
#print axioms JsProof.Test262.ForOf.Arguments.times
#print axioms JsProof.Test262.ForOf.Arguments.piece
#print axioms JsProof.Test262.ForOf.Arguments.scan
#print axioms JsProof.Test262.ForOf.Arguments.lex
#print axioms JsProof.Test262.ForOf.Arguments.atom
#print axioms JsProof.Test262.ForOf.Arguments.items
#print axioms JsProof.Test262.ForOf.Arguments.want
#print axioms JsProof.Test262.ForOf.Arguments.assignments
#print axioms JsProof.Test262.ForOf.Arguments.comparison
#print axioms JsProof.Test262.ForOf.Arguments.update
#print axioms JsProof.Test262.ForOf.Arguments.read
#print axioms JsProof.Test262.ForOf.Arguments.Pass
#print axioms JsProof.Test262.ForOf.Arguments.pass
#print axioms JsProof.Test262.ForOf.Arguments.replay
