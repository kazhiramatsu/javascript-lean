import Test262ForOfValues
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 42000
set_option maxHeartbeats 6000000

namespace JsProof.Test262.ForOf.Sequence.Tests

def accepted (src : String) : Bool :=
  match lexAll src with
  | .ok ts => match read ts with
    | some tasks => profile.check tasks
    | none => false
  | .error _ => false




def sample (middle : String) :=
  "var string='x\\ud800\\udc00\\ud801';var first='x';var second='" ++ middle ++
  "';var third='\\ud801';var iterationCount=0;for(var value of string){" ++
  "assert.sameValue(value,first);first=second;second=third;third=null;" ++
  "iterationCount+=1;}assert.sameValue(iterationCount,3);"

example : accepted (sample "𐀀") = true := by kernel_rfl
example : accepted (sample "\\ud800") = false := by kernel_rfl

example : pieces [0xD801,0xD802,0xDC01,0xDC00] =
    [[0xD801],[0xD802,0xDC01],[0xDC00]] := by kernel_rfl
example : pieces [0xD800] = [[0xD800]] := by kernel_rfl
example : pieces [] = [] := by kernel_rfl

def source (delta endAt gap : String) :=
  "var iterable={};iterable[Symbol.iterator]=function(){var j=0;return" ++ gap ++
  "{next:function(){j=j+" ++ delta ++ ";return {value:j,done:j===" ++ endAt ++
  "};}}};var expected=[3,6];var i=0;for(var x of iterable){" ++
  "assert.sameValue(x,expected[i]);i++;}assert.sameValue(i,2);"
example : accepted (source "3" "9" " ") = true := by kernel_rfl
example : accepted (source "3" "6" " ") = false := by kernel_rfl
example : accepted (source "3" "10" " ") = false := by kernel_rfl
example : accepted (source "0" "9" " ") = false := by kernel_rfl
example : accepted (source "3" "9" "\n") = false := by kernel_rfl

def closing (endOfBody : String) :=
  "function* values(){yield 9;" ++ endOfBody ++ "}var iterable=values();" ++
  "var expected=[9];var i=0;for(var x of iterable){assert.sameValue(x,expected[i]);" ++
  "i++;}assert.sameValue(i,1);"
example : accepted (closing "") = true := by kernel_rfl
example : accepted (closing "throw new Test262Error();") = false := by kernel_rfl
example : accepted (closing "yield 8;") = false := by kernel_rfl
example : accepted (closing "" ++ "i++;") = false := by kernel_rfl

def two : Pattern := ⟨.num 1,.num 2,2⟩
example : profile.check (.nested [.num 1,.num 2] two two) = true := by kernel_rfl
example : profile.check (.nested [.num 1,.num 2] two {two with count := 1}) = false :=
  by kernel_rfl
example : profile.check (.nested [.num 1,.num 2] {two with later := .num 3} two) = false :=
  by kernel_rfl


end JsProof.Test262.ForOf.Sequence.Tests

#print axioms JsProof.Test262.ForOf.Sequence.Log
#print axioms JsProof.Test262.ForOf.Sequence.Log.push
#print axioms JsProof.Test262.ForOf.Sequence.observe
#print axioms JsProof.Test262.ForOf.Sequence.ready
#print axioms JsProof.Test262.ForOf.Sequence.completed
#print axioms JsProof.Test262.ForOf.Sequence.last
#print axioms JsProof.Test262.ForOf.Sequence.finish
#print axioms JsProof.Test262.ForOf.Sequence.visits
#print axioms JsProof.Test262.ForOf.Sequence.execute
#print axioms JsProof.Test262.ForOf.Sequence.execute_exact
#print axioms JsProof.Test262.ForOf.Sequence.incremented
#print axioms JsProof.Test262.ForOf.Sequence.ordinary
#print axioms JsProof.Test262.ForOf.Sequence.unchanged
#print axioms JsProof.Test262.ForOf.Sequence.ordinary_exact
#print axioms JsProof.Test262.ForOf.Sequence.Row
#print axioms JsProof.Test262.ForOf.Sequence.reset
#print axioms JsProof.Test262.ForOf.Sequence.afterInner
#print axioms JsProof.Test262.ForOf.Sequence.grid
#print axioms JsProof.Test262.ForOf.Sequence.row_exact
#print axioms JsProof.Test262.ForOf.Sequence.rows
#print axioms JsProof.Test262.ForOf.Sequence.Nested
#print axioms JsProof.Test262.ForOf.Sequence.nested_exact
#print axioms JsProof.Test262.ForOf.Sequence.nested_count
#print axioms JsProof.Test262.ForOf.Sequence.Counter
#print axioms JsProof.Test262.ForOf.Sequence.Counter.bump
#print axioms JsProof.Test262.ForOf.Sequence.Counter.emit
#print axioms JsProof.Test262.ForOf.Sequence.custom
#print axioms JsProof.Test262.ForOf.Sequence.advance
#print axioms JsProof.Test262.ForOf.Sequence.atLimit
#print axioms JsProof.Test262.ForOf.Sequence.notYet
#print axioms JsProof.Test262.ForOf.Sequence.custom_effects
#print axioms JsProof.Test262.ForOf.Sequence.generic
#print axioms JsProof.Test262.ForOf.Sequence.generic_count
#print axioms JsProof.Test262.ForOf.Sequence.pieces
#print axioms JsProof.Test262.ForOf.Sequence.Segments
#print axioms JsProof.Test262.ForOf.Sequence.segmentation
#print axioms JsProof.Test262.ForOf.Sequence.Segments.invert
#print axioms JsProof.Test262.ForOf.Sequence.segments_iff
#print axioms JsProof.Test262.ForOf.Sequence.tokens
#print axioms JsProof.Test262.ForOf.Sequence.iterText
#print axioms JsProof.Test262.ForOf.Sequence.text_complete
#print axioms JsProof.Test262.ForOf.Sequence.Pattern
#print axioms JsProof.Test262.ForOf.Sequence.Pattern.accept
#print axioms JsProof.Test262.ForOf.Sequence.pattern_iff
#print axioms JsProof.Test262.ForOf.Sequence.innerOK
#print axioms JsProof.Test262.ForOf.Sequence.checkGrid
#print axioms JsProof.Test262.ForOf.Sequence.marked
#print axioms JsProof.Test262.ForOf.Sequence.Producer
#print axioms JsProof.Test262.ForOf.Sequence.Producer.values
#print axioms JsProof.Test262.ForOf.Sequence.Program
#print axioms JsProof.Test262.ForOf.Sequence.Report
#print axioms JsProof.Test262.ForOf.Sequence.evaluate
#print axioms JsProof.Test262.ForOf.Sequence.accept
#print axioms JsProof.Test262.ForOf.Sequence.flat_iff
#print axioms JsProof.Test262.ForOf.Sequence.text_values
#print axioms JsProof.Test262.ForOf.Sequence.number
#print axioms JsProof.Test262.ForOf.Sequence.numbers
#print axioms JsProof.Test262.ForOf.Sequence.ordinaryChecks
#print axioms JsProof.Test262.ForOf.Sequence.customRead
#print axioms JsProof.Test262.ForOf.Sequence.rhs
#print axioms JsProof.Test262.ForOf.Sequence.startLevel
#print axioms JsProof.Test262.ForOf.Sequence.generatedRead
#print axioms JsProof.Test262.ForOf.Sequence.names
#print axioms JsProof.Test262.ForOf.Sequence.textVar
#print axioms JsProof.Test262.ForOf.Sequence.queue
#print axioms JsProof.Test262.ForOf.Sequence.shift
#print axioms JsProof.Test262.ForOf.Sequence.textRead
#print axioms JsProof.Test262.ForOf.Sequence.bounded
#print axioms JsProof.Test262.ForOf.Sequence.read
#print axioms JsProof.Test262.ForOf.Sequence.read_bounded
#print axioms JsProof.Test262.ForOf.Sequence.profile
#print axioms JsProof.Test262.ForOf.Sequence.Verified
#print axioms JsProof.Test262.ForOf.Sequence.verified
#print axioms JsProof.Test262.ForOf.Sequence.prefix_exact
#print axioms JsProof.Test262.ForOf.Sequence.ExactNumbers
#print axioms JsProof.Test262.ForOf.Sequence.arithmetic
#print axioms JsProof.Test262.ForOf.Sequence.source_verified
