import Test262TryCatch
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 42000
set_option maxHeartbeats 6000000

namespace JsProof.Test262.TryCatch.Tests

def accepted (src : String) : Bool :=
  match lex src with
  | .ok ts => match parse ts with
    | some task => check task
    | none => false
  | .error _ => false



def sample (target want : String) := "var o={foo:2};try{throw o;}catch(e){var foo=3;}assert.sameValue(" ++ target ++ "," ++ want ++ ");"

theorem declared : accepted (sample "foo" "3") = true := by kernel_rfl

def optionalCase (want : String) :=
  "let x=9;let ranCatch=false;try{x=5;throw new Error();}catch{let x=1;let y=true;ranCatch=true;}" ++
  "assert(ranCatch,'catch');assert.sameValue(x," ++ want ++ ");assert.throws(ReferenceError,function(){y;});"

theorem restored : accepted (optionalCase "5") = true := by kernel_rfl

theorem noWriteThrough : accepted (sample "o.foo" "2") = true := by kernel_rfl
theorem projectedBad : accepted (sample "o.foo" "3") = false := by kernel_rfl
theorem unbound : accepted (sample "e.foo" "2") = false := by kernel_rfl
theorem innerHidden : accepted (optionalCase "1") = false := by kernel_rfl
theorem unaltered : accepted (optionalCase "9") = false := by kernel_rfl
theorem trailing : accepted (optionalCase "5" ++ "x=9;") = false := by kernel_rfl

def expObj (n : String) :=
  "var o={foo:8};var catchAccessed=false;try{throw o;}catch(expObj){catchAccessed=(expObj.foo==" ++
  n ++ ");}assert(catchAccessed,'read');catchAccessed=false;try{expObj;}catch(e){" ++
  "catchAccessed=e instanceof ReferenceError}assert(catchAccessed,'missing');"

theorem absent : accepted (expObj "8") = true := by kernel_rfl
theorem failed : accepted (expObj "9") = false := by kernel_rfl
theorem coercion : accepted (expObj "'8'") = false := by kernel_rfl

def replaced (kind : String) :=
  "assert.throws(" ++ kind ++ ",function(){try{throw new Error();}catch{throw new Test262Error();}});"

theorem correctType : accepted (replaced "Test262Error") = true := by kernel_rfl
theorem wrongType : accepted (replaced "Error") = false := by kernel_rfl


end JsProof.Test262.TryCatch.Tests

#print axioms JsProof.Test262.TryCatch.V
#print axioms JsProof.Test262.TryCatch.Binding
#print axioms JsProof.Test262.TryCatch.Frame
#print axioms JsProof.Test262.TryCatch.State
#print axioms JsProof.Test262.TryCatch.World
#print axioms JsProof.Test262.TryCatch.Action
#print axioms JsProof.Test262.TryCatch.Handler
#print axioms JsProof.Test262.TryCatch.key
#print axioms JsProof.Test262.TryCatch.field
#print axioms JsProof.Test262.TryCatch.global
#print axioms JsProof.Test262.TryCatch.realm
#print axioms JsProof.Test262.TryCatch.calls
#print axioms JsProof.Test262.TryCatch.lookup
#print axioms JsProof.Test262.TryCatch.load
#print axioms JsProof.Test262.TryCatch.enter
#print axioms JsProof.Test262.TryCatch.store
#print axioms JsProof.Test262.TryCatch.context
#print axioms JsProof.Test262.TryCatch.scopes
#print axioms JsProof.Test262.TryCatch.read
#print axioms JsProof.Test262.TryCatch.fetch
#print axioms JsProof.Test262.TryCatch.write
#print axioms JsProof.Test262.TryCatch.localBlock
#print axioms JsProof.Test262.TryCatch.catchAs
#print axioms JsProof.Test262.TryCatch.assign
#print axioms JsProof.Test262.TryCatch.property
#print axioms JsProof.Test262.TryCatch.referenceCheck
#print axioms JsProof.Test262.TryCatch.missing
#print axioms JsProof.Test262.TryCatch.local_read
#print axioms JsProof.Test262.TryCatch.wrote_iff
#print axioms JsProof.Test262.TryCatch.exit_iff
#print axioms JsProof.Test262.TryCatch.restored
#print axioms JsProof.Test262.TryCatch.caught_local
#print axioms JsProof.Test262.TryCatch.not_captured
#print axioms JsProof.Test262.TryCatch.reference_instance
#print axioms JsProof.Test262.TryCatch.accept
#print axioms JsProof.Test262.TryCatch.Accepted
#print axioms JsProof.Test262.TryCatch.accept_iff
#print axioms JsProof.Test262.TryCatch.Seed
#print axioms JsProof.Test262.TryCatch.Initializer
#print axioms JsProof.Test262.TryCatch.ReadBack
#print axioms JsProof.Test262.TryCatch.Decl
#print axioms JsProof.Test262.TryCatch.Seed.initial
#print axioms JsProof.Test262.TryCatch.Seed.attempt
#print axioms JsProof.Test262.TryCatch.declareVar
#print axioms JsProof.Test262.TryCatch.seen
#print axioms JsProof.Test262.TryCatch.Decl.answer
#print axioms JsProof.Test262.TryCatch.Decl.Right
#print axioms JsProof.Test262.TryCatch.declaration_iff
#print axioms JsProof.Test262.TryCatch.hoisted
#print axioms JsProof.Test262.TryCatch.non_alias
#print axioms JsProof.Test262.TryCatch.var_escapes
#print axioms JsProof.Test262.TryCatch.separate_functions
#print axioms JsProof.Test262.TryCatch.num
#print axioms JsProof.Test262.TryCatch.flag
#print axioms JsProof.Test262.TryCatch.before
#print axioms JsProof.Test262.TryCatch.inspect
#print axioms JsProof.Test262.TryCatch.first
#print axioms JsProof.Test262.TryCatch.second
#print axioms JsProof.Test262.TryCatch.step
#print axioms JsProof.Test262.TryCatch.examined
#print axioms JsProof.Test262.TryCatch.Examined
#print axioms JsProof.Test262.TryCatch.examined_iff
#print axioms JsProof.Test262.TryCatch.expired
#print axioms JsProof.Test262.TryCatch.Block
#print axioms JsProof.Test262.TryCatch.Block.begin
#print axioms JsProof.Test262.TryCatch.Block.attempt
#print axioms JsProof.Test262.TryCatch.Block.handler
#print axioms JsProof.Test262.TryCatch.Block.finalState
#print axioms JsProof.Test262.TryCatch.lexical
#print axioms JsProof.Test262.TryCatch.Block.observe
#print axioms JsProof.Test262.TryCatch.Block.Passed
#print axioms JsProof.Test262.TryCatch.lexical_iff
#print axioms JsProof.Test262.TryCatch.replacement
#print axioms JsProof.Test262.TryCatch.tester
#print axioms JsProof.Test262.TryCatch.replacement_throws
#print axioms JsProof.Test262.TryCatch.Program
#print axioms JsProof.Test262.TryCatch.result
#print axioms JsProof.Test262.TryCatch.result_iff
#print axioms JsProof.Test262.TryCatch.agrees
#print axioms JsProof.Test262.TryCatch.Passed
#print axioms JsProof.Test262.TryCatch.agrees_iff
#print axioms JsProof.Test262.TryCatch.check
#print axioms JsProof.Test262.TryCatch.Observed
#print axioms JsProof.Test262.TryCatch.check_iff
#print axioms JsProof.Test262.TryCatch.lex
#print axioms JsProof.Test262.TryCatch.Reader
#print axioms JsProof.Test262.TryCatch.literal
#print axioms JsProof.Test262.TryCatch.throwErrorValue
#print axioms JsProof.Test262.TryCatch.raise
#print axioms JsProof.Test262.TryCatch.assertSame
#print axioms JsProof.Test262.TryCatch.assertTrue
#print axioms JsProof.Test262.TryCatch.throws
#print axioms JsProof.Test262.TryCatch.payload
#print axioms JsProof.Test262.TryCatch.seed
#print axioms JsProof.Test262.TryCatch.rhs
#print axioms JsProof.Test262.TryCatch.requested
#print axioms JsProof.Test262.TryCatch.declaration
#print axioms JsProof.Test262.TryCatch.escape
#print axioms JsProof.Test262.TryCatch.lexicalScript
#print axioms JsProof.Test262.TryCatch.replaceScript
#print axioms JsProof.Test262.TryCatch.parse
#print axioms JsProof.Test262.TryCatch.Pass
#print axioms JsProof.Test262.TryCatch.pass_both
#print axioms JsProof.Test262.TryCatch.replay
#print axioms JsProof.Test262.TryCatch.Tests.declared
#print axioms JsProof.Test262.TryCatch.Tests.restored
#print axioms JsProof.Test262.TryCatch.Tests.noWriteThrough
#print axioms JsProof.Test262.TryCatch.Tests.projectedBad
#print axioms JsProof.Test262.TryCatch.Tests.unbound
#print axioms JsProof.Test262.TryCatch.Tests.innerHidden
#print axioms JsProof.Test262.TryCatch.Tests.unaltered
#print axioms JsProof.Test262.TryCatch.Tests.trailing
#print axioms JsProof.Test262.TryCatch.Tests.absent
#print axioms JsProof.Test262.TryCatch.Tests.failed
#print axioms JsProof.Test262.TryCatch.Tests.coercion
#print axioms JsProof.Test262.TryCatch.Tests.correctType
#print axioms JsProof.Test262.TryCatch.Tests.wrongType
