import Test262SmGeneratorSyntax
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.SmGeneratorSyntax.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved
example : classify .indirect (GeneratorMeta.ascii "function* g(){ yield\n* foo }") = some .star := by kernel_rfl
example : classify .indirect (GeneratorMeta.ascii "function* g(){ yield *\nfoo }") = none := by kernel_rfl
example : classify .indirect (GeneratorMeta.ascii "function *g(){yield ? yield : yield}") = some .conditional := by kernel_rfl
example : classify .indirect (GeneratorMeta.ascii "function *g(){(yield) ? yield : yield}") = none := by kernel_rfl
example : classify .indirect (GeneratorMeta.ascii "function *g(){yield: 6}") = some .label := by kernel_rfl
example : classify .indirect (GeneratorMeta.ascii "function f(){yield: 9}") = none := by kernel_rfl
example : classify .indirect (GeneratorMeta.ascii "function f(){'use strict'; yield: 9}") = some .label := by kernel_rfl
example : classify .indirect (GeneratorMeta.ascii "function f(){'use\\x20strict'; yield: 9}") = none := by kernel_rfl
example : classify .indirect (GeneratorMeta.ascii "function* f(){yield = 9;}") = some .assignment := by kernel_rfl
example : classify .indirect (GeneratorMeta.ascii "function* g(){yield 3 + yield 5;}") = some .additive := by kernel_rfl
example : classify .indirect (GeneratorMeta.ascii "function* g(){yield 3 + (yield 5);}") = none := by kernel_rfl
example : classify .indirect (GeneratorMeta.ascii "function f(){'use strict'; var yield = 11;}") = some .variable := by kernel_rfl
example : classify .indirect (GeneratorMeta.ascii "function* f(){function yield() {}}") = some .name := by kernel_rfl
example : classify .indirect (GeneratorMeta.ascii "function* f(){(function yield() {});}") = none := by kernel_rfl
example : classify .indirect (GeneratorMeta.ascii "function f(){(function* yield() {});}") = some .name := by kernel_rfl
example : classify .indirect (GeneratorMeta.ascii "function* yield(){'use strict';yield 5;}") = some .name := by kernel_rfl
example : classify .indirect (GeneratorMeta.ascii "function* g(yield){}") = some .formal := by kernel_rfl
example : classify .indirect (GeneratorMeta.ascii "function* g(){unknown @}") = none := by kernel_rfl
example : classify .indirect (GeneratorMeta.ascii "function* g(){yield = 1;} var after=0;") = none := by kernel_rfl
example : inspect "function assertSyntaxError(str){var msg;var evil=eval;assert.throws(SyntaxError,function(){evil(str);});}function* g(){(yield)\n? yield\n: yield} function* yield(){yield 9;} function f(){function* yield(){}}assert.throws(SyntaxError,()=>Function(\"function* f() {yield\\n* foo}\"));assertIteratorNext(function *(){yield\n9}(),undefined)\nassertSyntaxError(\"function *g(yield) {yield (12);}\")\n" = some true := by kernel_rfl
example : inspect "function assertSyntaxError(str){var msg;var evil=eval;assert.throws(SyntaxError,function(){evil(str);});}function* g(){(yield)\n? yield\n: yield} function* yield(){yield 9;} function f(){function* yield(){}}assert.throws(SyntaxError,()=>Function(\"function* f() {yield\\n* foo}\"));assertIteratorNext(function *(){yield 9}(),undefined)\nassertSyntaxError(\"function *g(yield) {yield (12);}\")\n" = some false := by kernel_rfl
example : inspect "function assertSyntaxError(str){var msg;var evil=eval;assert.throws(SyntaxError,function(){evil(str);});}function* g(){(yield)\n? yield\n: yield} function* yield(){yield 9;} function f(){function* yield(){}}assert.throws(SyntaxError,()=>Function(\"function* f() {yield * foo}\"));assertIteratorNext(function *(){yield\n9}(),undefined)\nassertSyntaxError(\"function *g(yield) {yield (12);}\")\n" = some false := by kernel_rfl
example : inspect "function assertSyntaxError(str){var msg;var evil=eval;assert.throws(SyntaxError,function(){evil(str);});}function* g(){(yield)\n? yield\n: yield} function* yield(){yield 9;} function f(){function* yield(){}}assert.throws(SyntaxError,()=>Function(\"function* f() {yield\\n* foo}\"));assertIteratorNext(function *(){yield\n9}(),undefined)\nassertSyntaxError(\"function *g(obj) {yield (12);}\")\n" = some false := by kernel_rfl
example : inspect "function assertSyntaxError(str){var msg;var evil=eval;assert.throws(SyntaxError,function(){evil(str);});}function* g(){(yield)\n? yield\n: yield} function* yield(){yield 9;} function* f(){function* yield(){}}assert.throws(SyntaxError,()=>Function(\"function* f() {yield\\n* foo}\"));assertIteratorNext(function *(){yield\n9}(),undefined)\nassertSyntaxError(\"function *g(yield) {yield (12);}\")\n" = some false := by kernel_rfl
example : inspect "function assertSyntaxError(str){var msg;var evil=eval;assert.throws(SyntaxError,function(){evil(str);});}function* g(){(yield)\n? yield\n: yield} function* yield(){yield 9;} function f(){function* yield(){}}assert.throws(SyntaxError,()\n=>Function(\"function* f() {yield\\n* foo}\"));assertIteratorNext(function *(){yield\n9}(),undefined)\nassertSyntaxError(\"function *g(yield) {yield (12);}\")\n" = none := by kernel_rfl
example : inspect "function assertSyntaxError(str){var msg;var evil=eval;assert.throws(SyntaxError,function(){eval(str);});}function* g(){(yield)\n? yield\n: yield} function* yield(){yield 9;} function f(){function* yield(){}}assert.throws(SyntaxError,()=>Function(\"function* f() {yield\\n* foo}\"));assertIteratorNext(function *(){yield\n9}(),undefined)\nassertSyntaxError(\"function *g(yield) {yield (12);}\")\n" = none := by kernel_rfl
example : inspect "function assertSyntaxError(str){var msg;var evil=eval;assert.throws(SyntaxError,function(){evil(str);});}function* g(){(yield)\n? yield\n: yield} function* yield(){yield 9;} function f(){function* yield(){}}assert.throws(SyntaxError,()=>Function(\"function* f() {yield\\n* foo}\"));assertIteratorNext(function *(){yield\n9}(),undefined) assertSyntaxError(\"function *g(yield) {yield (12);}\")\n" = none := by kernel_rfl

end JsProof.Test262.SmGeneratorSyntax.Tests

#print axioms JsProof.Test262.SmScanner.Scheme
#print axioms JsProof.Test262.SmScanner.lex
#print axioms JsProof.Test262.SmScanner.bytes_append
#print axioms JsProof.Test262.SmScanner.block
#print axioms JsProof.Test262.SmScanner.combine
#print axioms JsProof.Test262.SmScanner.scan_extra
#print axioms JsProof.Test262.SmScanner.Piece
#print axioms JsProof.Test262.SmScanner.Piece.next
#print axioms JsProof.Test262.SmScanner.Piece.feed
#print axioms JsProof.Test262.SmScanner.Piece.gap
#print axioms JsProof.Test262.SmScanner.Piece.before
#print axioms JsProof.Test262.SmScanner.Scanned
#print axioms JsProof.Test262.SmScanner.Piece.Verified
#print axioms JsProof.Test262.SmScanner.Piece.Finished
#print axioms JsProof.Test262.SmScanner.Piece.boundary
#print axioms JsProof.Test262.SmScanner.Piece.join
#print axioms JsProof.Test262.SmScanner.Piece.endOfInput
#print axioms JsProof.Test262.SmScanner.lexical
#print axioms JsProof.Test262.SmGeneratorSyntax.directive
#print axioms JsProof.Test262.SmGeneratorSyntax.piece
#print axioms JsProof.Test262.SmGeneratorSyntax.scan
#print axioms JsProof.Test262.SmGeneratorSyntax.scheme
#print axioms JsProof.Test262.SmGeneratorSyntax.lex
#print axioms JsProof.Test262.SmGeneratorSyntax.code
#print axioms JsProof.Test262.SmGeneratorSyntax.rescan
#print axioms JsProof.Test262.SmGeneratorSyntax.Recovered
#print axioms JsProof.Test262.SmGeneratorSyntax.recovered
#print axioms JsProof.Test262.SmGeneratorSyntax.Position
#print axioms JsProof.Test262.SmGeneratorSyntax.Fault
#print axioms JsProof.Test262.SmGeneratorSyntax.Use
#print axioms JsProof.Test262.SmGeneratorSyntax.Form
#print axioms JsProof.Test262.SmGeneratorSyntax.reserved
#print axioms JsProof.Test262.SmGeneratorSyntax.declaration_name
#print axioms JsProof.Test262.SmGeneratorSyntax.expression_name
#print axioms JsProof.Test262.SmGeneratorSyntax.independent
#print axioms JsProof.Test262.SmGeneratorSyntax.strict_name
#print axioms JsProof.Test262.SmGeneratorSyntax.useError
#print axioms JsProof.Test262.SmGeneratorSyntax.diagnose
#print axioms JsProof.Test262.SmGeneratorSyntax.nested_declaration
#print axioms JsProof.Test262.SmGeneratorSyntax.nested_expression
#print axioms JsProof.Test262.SmGeneratorSyntax.delegate_break
#print axioms JsProof.Test262.SmGeneratorSyntax.splitBody
#print axioms JsProof.Test262.SmGeneratorSyntax.tightOperands
#print axioms JsProof.Test262.SmGeneratorSyntax.allowedGenerator
#print axioms JsProof.Test262.SmGeneratorSyntax.recognize
#print axioms JsProof.Test262.SmGeneratorSyntax.functionForm
#print axioms JsProof.Test262.SmGeneratorSyntax.Mode
#print axioms JsProof.Test262.SmGeneratorSyntax.prepared
#print axioms JsProof.Test262.SmGeneratorSyntax.classify
#print axioms JsProof.Test262.SmGeneratorSyntax.Malformed
#print axioms JsProof.Test262.SmGeneratorSyntax.invalid
#print axioms JsProof.Test262.SmGeneratorSyntax.invalid_iff
#print axioms JsProof.Test262.SmGeneratorSyntax.Event
#print axioms JsProof.Test262.SmGeneratorSyntax.Program
#print axioms JsProof.Test262.SmGeneratorSyntax.item
#print axioms JsProof.Test262.SmGeneratorSyntax.items
#print axioms JsProof.Test262.SmGeneratorSyntax.parse
#print axioms JsProof.Test262.SmGeneratorSyntax.make
#print axioms JsProof.Test262.SmGeneratorSyntax.host
#print axioms JsProof.Test262.SmGeneratorSyntax.old
#print axioms JsProof.Test262.SmGeneratorSyntax.start
#print axioms JsProof.Test262.SmGeneratorSyntax.First
#print axioms JsProof.Test262.SmGeneratorSyntax.first_exact
#print axioms JsProof.Test262.SmGeneratorSyntax.first
#print axioms JsProof.Test262.SmGeneratorSyntax.First.break
#print axioms JsProof.Test262.SmGeneratorSyntax.Invalid
#print axioms JsProof.Test262.SmGeneratorSyntax.invalid_decided
#print axioms JsProof.Test262.SmGeneratorSyntax.Step
#print axioms JsProof.Test262.SmGeneratorSyntax.valid
#print axioms JsProof.Test262.SmGeneratorSyntax.step_iff
#print axioms JsProof.Test262.SmGeneratorSyntax.Steps
#print axioms JsProof.Test262.SmGeneratorSyntax.steps_iff
#print axioms JsProof.Test262.SmGeneratorSyntax.cost
#print axioms JsProof.Test262.SmGeneratorSyntax.total
#print axioms JsProof.Test262.SmGeneratorSyntax.Preserved
#print axioms JsProof.Test262.SmGeneratorSyntax.alloc
#print axioms JsProof.Test262.SmGeneratorSyntax.Step.effects
#print axioms JsProof.Test262.SmGeneratorSyntax.Steps.effects
#print axioms JsProof.Test262.SmGeneratorSyntax.isIndirect
#print axioms JsProof.Test262.SmGeneratorSyntax.isCtor
#print axioms JsProof.Test262.SmGeneratorSyntax.isNext
#print axioms JsProof.Test262.SmGeneratorSyntax.exercised
#print axioms JsProof.Test262.SmGeneratorSyntax.approved
#print axioms JsProof.Test262.SmGeneratorSyntax.Runs
#print axioms JsProof.Test262.SmGeneratorSyntax.approved_iff
#print axioms JsProof.Test262.SmGeneratorSyntax.Pass
#print axioms JsProof.Test262.SmGeneratorSyntax.verified
#print axioms JsProof.Test262.SmGeneratorSyntax.Pass.replay
