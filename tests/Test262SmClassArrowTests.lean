import Test262SmClassArrow
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.SmClassArrow.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved
example : approved ⟨"a",.shared "a"⟩ = false := by kernel_rfl
example : approved ⟨"c",.escape "c"⟩ = false := by kernel_rfl
example : result ⟨"r",.inside⟩ = 9 := by kernel_rfl
example : result ⟨"r",.shared "s"⟩ = 10 := by kernel_rfl
example : inspect "new class extends class{} {constructor(){let readIt=()=>this;assert.throws(ReferenceError,readIt);super();assert.sameValue(readIt(),this);}}();" = some true := by kernel_rfl
example : inspect "new class extends class{} {constructor(){let a=(()=>this);let b=()=>super();assert.throws(ReferenceError,a);assert.sameValue(b(),a());}}();" = some true := by kernel_rfl
example : inspect "let later;class job extends class {}{constructor(){later=(()=>this);super();}}assert.sameValue(new job(),later());" = some true := by kernel_rfl
example : inspect "new class extends class{} {constructor(){let a=()=>this;let b=(()=>super());assert.throws(ReferenceError,a);assert.sameValue(b(),a());}}();" = some true := by kernel_rfl
example : inspect "new class extends class{} {constructor(){let readIt=()\n=>this;assert.throws(ReferenceError,readIt);super();assert.sameValue(readIt(),this);}}();" = none := by kernel_rfl
example : inspect "new class extends class{} {constructor(){let readIt=()=>this;assert.throws(ReferenceError,readIt);super();assert.sameValue(another(),this);}}();" = none := by kernel_rfl
example : inspect "new class extends class{} {constructor(){let readIt=()=>this;assert.throws(TypeError,readIt);super();assert.sameValue(readIt(),this);}}();" = none := by kernel_rfl
example : inspect "new class extends class{} {constructor(){let readIt=()=>this;assert.throws(ReferenceError,readIt);assert.sameValue(readIt(),this);}}();" = none := by kernel_rfl
example : inspect "new class extends class{} {constructor(){let assert=()=>this;assert.throws(ReferenceError,assert);super();assert.sameValue(assert(),this);}}();" = none := by kernel_rfl
example : inspect "new class extends class{} {constructor(){let a=(()=>this);let a=()=>super();assert.throws(ReferenceError,a);assert.sameValue(a(),a());}}();" = none := by kernel_rfl
example : inspect "new class extends class{} {constructor(){let a=(()=>this);let b=()=>super();assert.throws(ReferenceError,a);assert.sameValue(a(),b());}}();" = none := by kernel_rfl
example : inspect "new class extends class{} {constructor(){let a=(()=>this);let b=()=>this;assert.throws(ReferenceError,a);assert.sameValue(b(),a());}}();" = none := by kernel_rfl
example : inspect "let job;class job extends class {}{constructor(){job=(()=>this);super();}}assert.sameValue(new job(),job());" = none := by kernel_rfl
example : inspect "let later;class job extends class {}{constructor(){let later=(()=>this);super();}}assert.sameValue(new job(),later());" = none := by kernel_rfl
example : inspect "let later;class job extends class {}{constructor(){later=(()=>this);super();}}assert.sameValue(new fake(),later());" = none := by kernel_rfl
example : inspect "let later;class job extends class {}{constructor(){later=(()=>this);super();}}assert.sameValue(new job(),later());x()" = none := by kernel_rfl

end JsProof.Test262.SmClassArrow.Tests

#print axioms JsProof.Test262.SmClassArrow.Code
#print axioms JsProof.Test262.SmClassArrow.Closure
#print axioms JsProof.Test262.SmClassArrow.fn
#print axioms JsProof.Test262.SmClassArrow.save
#print axioms JsProof.Test262.SmClassArrow.Live
#print axioms JsProof.Test262.SmClassArrow.saved
#print axioms JsProof.Test262.SmClassArrow.Live.alongside
#print axioms JsProof.Test262.SmClassArrow.Live.distinct
#print axioms JsProof.Test262.SmClassArrow.Live.note
#print axioms JsProof.Test262.SmClassArrow.Live.bound
#print axioms JsProof.Test262.SmClassArrow.Super
#print axioms JsProof.Test262.SmClassArrow.call
#print axioms JsProof.Test262.SmClassArrow.Invoked
#print axioms JsProof.Test262.SmClassArrow.denied
#print axioms JsProof.Test262.SmClassArrow.read
#print axioms JsProof.Test262.SmClassArrow.early
#print axioms JsProof.Test262.SmClassArrow.late
#print axioms JsProof.Test262.SmClassArrow.lexical_super
#print axioms JsProof.Test262.SmClassArrow.lex
#print axioms JsProof.Test262.SmClassArrow.scheme
#print axioms JsProof.Test262.SmClassArrow.piece
#print axioms JsProof.Test262.SmClassArrow.Site
#print axioms JsProof.Test262.SmClassArrow.Program
#print axioms JsProof.Test262.SmClassArrow.Site.name
#print axioms JsProof.Test262.SmClassArrow.Distinct
#print axioms JsProof.Test262.SmClassArrow.separated
#print axioms JsProof.Test262.SmClassArrow.distinct_iff
#print axioms JsProof.Test262.SmClassArrow.id
#print axioms JsProof.Test262.SmClassArrow.declared
#print axioms JsProof.Test262.SmClassArrow.closure
#print axioms JsProof.Test262.SmClassArrow.throws
#print axioms JsProof.Test262.SmClassArrow.same
#print axioms JsProof.Test262.SmClassArrow.internal
#print axioms JsProof.Test262.SmClassArrow.escaped
#print axioms JsProof.Test262.SmClassArrow.parse
#print axioms JsProof.Test262.SmClassArrow.initial
#print axioms JsProof.Test262.SmClassArrow.reader
#print axioms JsProof.Test262.SmClassArrow.earlyState
#print axioms JsProof.Test262.SmClassArrow.constructor
#print axioms JsProof.Test262.SmClassArrow.active
#print axioms JsProof.Test262.SmClassArrow.complete
#print axioms JsProof.Test262.SmClassArrow.result
#print axioms JsProof.Test262.SmClassArrow.Saved
#print axioms JsProof.Test262.SmClassArrow.prepared
#print axioms JsProof.Test262.SmClassArrow.Probed
#print axioms JsProof.Test262.SmClassArrow.Saved.before
#print axioms JsProof.Test262.SmClassArrow.Saved.stored
#print axioms JsProof.Test262.SmClassArrow.Invoke
#print axioms JsProof.Test262.SmClassArrow.Constructed
#print axioms JsProof.Test262.SmClassArrow.Saved.constructed
#print axioms JsProof.Test262.SmClassArrow.finish
#print axioms JsProof.Test262.SmClassArrow.observed
#print axioms JsProof.Test262.SmClassArrow.checked
#print axioms JsProof.Test262.SmClassArrow.completion
#print axioms JsProof.Test262.SmClassArrow.Compared
#print axioms JsProof.Test262.SmClassArrow.Saved.compared
#print axioms JsProof.Test262.SmClassArrow.check
#print axioms JsProof.Test262.SmClassArrow.Saved.checks
#print axioms JsProof.Test262.SmClassArrow.approved
#print axioms JsProof.Test262.SmClassArrow.Runs
#print axioms JsProof.Test262.SmClassArrow.approved_iff
#print axioms JsProof.Test262.SmClassArrow.Runs.same_closure
#print axioms JsProof.Test262.SmClassArrow.Runs.result_shape
#print axioms JsProof.Test262.SmClassArrow.Pass
#print axioms JsProof.Test262.SmClassArrow.verified
#print axioms JsProof.Test262.SmClassArrow.Pass.replay
