import Test262AsyncMeta
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 42000
set_option maxHeartbeats 6000000

namespace JsProof.Test262.AsyncMeta.Tests

private def read (s : String) : Option Program := do
  let .ok tokens := lexAll s | none
  parse tokens



private def accepts (policy : Policy) (s : String) :=
  (read s).any (fun p => AsyncMeta.check p policy)

private def ctorDecl := "var AsyncGeneratorFunction=Object.getPrototypeOf(async function*(){}).constructor;"
private def dynamicProperty := ctorDecl ++ "var instance=AsyncGeneratorFunction('x','y','');" ++
  "verifyProperty(instance,'length',{value:2,enumerable:false,writable:false,configurable:true});" ++
  "assert.sameValue(AsyncGeneratorFunction('x').length,0)"
private def base := "async function* g(){}var AsyncGenerator=Object.getPrototypeOf(g);" ++
  "var AsyncGeneratorPrototype=AsyncGenerator.prototype;"
private def referenced := base ++ "verifyProperty(AsyncGeneratorPrototype,'constructor'," ++
  "{value:AsyncGenerator,enumerable:false,writable:false,configurable:true,})"
private def identity := "async function* g(){}" ++
  "const AsyncIteratorPrototype=Object.getPrototypeOf(Object.getPrototypeOf(g.prototype))\n" ++
  "const getAsyncIterator=AsyncIteratorPrototype[Symbol.asyncIterator];" ++
  "const thisValues=[undefined,12n,{},Symbol(),true,null];for(const thisValue of thisValues){" ++
  "assert.sameValue(getAsyncIterator.call(thisValue),thisValue)}"

example : accepts ⟨true,true⟩ dynamicProperty = true := by kernel_rfl
example : accepts ⟨true,false⟩ referenced = true := by kernel_rfl
example : accepts ⟨false,false⟩ identity = true := by kernel_rfl

private def dynamic := ctorDecl ++ "var instance=AsyncGeneratorFunction('x');" ++
  "assert(instance instanceof AsyncGeneratorFunction);" ++
  "assert(new AsyncGeneratorFunction() instanceof AsyncGeneratorFunction);" ++
  "assert.throws(TypeError,function(){new instance()})"
private def symbols := "async function* generator(){}" ++
  "var AsyncIteratorPrototype=Object.getPrototypeOf(Object.getPrototypeOf(generator.prototype));" ++
  "assert.sameValue(typeof AsyncIteratorPrototype[Symbol.asyncIterator],'function');" ++
  "verifyProperty(AsyncIteratorPrototype,Symbol.asyncIterator," ++
  "{enumerable:false,writable:true,configurable:true,})"
private def empty := "var AsyncGeneratorFunctionPrototype=Object.getPrototypeOf(async function*(){});" ++
  "assert(!AsyncGeneratorFunctionPrototype.hasOwnProperty('length'));" ++
  "assert.throws(TypeError,function(){AsyncGeneratorFunctionPrototype()})"

example : accepts ⟨false,true⟩ dynamic = true := by kernel_rfl
example : accepts ⟨true,false⟩ symbols = true := by kernel_rfl
example : accepts ⟨false,false⟩ empty = true := by kernel_rfl
example : accepts ⟨false,true⟩ dynamicProperty = false := by kernel_rfl
example : accepts ⟨true,false⟩ dynamicProperty = false := by kernel_rfl
example : accepts ⟨false,true⟩ identity = false := by kernel_rfl
example : accepts ⟨false,false⟩ base = false := by kernel_rfl
example : accepts ⟨false,false⟩ (base ++ "assert.sameValue(typeof AsyncGenerator,'function')") =
    false := by kernel_rfl
example : (read (base ++ "assert(AsyncGeneratorPrototype.next())")).isSome = false :=
  by kernel_rfl
example : (read ("async/*\n*/function* g(){}assert(true)")).isSome = false := by kernel_rfl
example : (read ("var AsyncGeneratorFunction=1;assert(true)")).isSome = false := by kernel_rfl
example : (read ("var Promise=1;assert(true)")).isSome = false := by kernel_rfl
example : (read (ctorDecl ++ "var instance=AsyncGeneratorFunction('await','');assert(true)")).isSome =
    false := by kernel_rfl
example : (read (ctorDecl ++ "var instance=AsyncGeneratorFunction('x','x','');assert(true)")).isSome =
    false := by kernel_rfl
example : (read (ctorDecl ++ "var instance=AsyncGeneratorFunction('evil()');assert(true)")).isSome =
    false := by kernel_rfl
example : (read (identity ++ "bad()")).isSome = false := by kernel_rfl
example : (read (base ++ "assert.sameValue(04n,4n)")).isSome = false := by kernel_rfl
example : (read (base ++ "assert.sameValue(4nfoo,4n)")).isSome = false := by kernel_rfl
example : (read (base ++ "assert.sameValue(4 n,4n)")).isSome = false := by kernel_rfl

private def descriptor (value : String) :=
  base ++ "verifyProperty(AsyncGeneratorPrototype,'next',{enumerable:false,writable:" ++
  value ++ ",configurable:true})"
example : accepts ⟨true,false⟩ (descriptor "true") = true := by kernel_rfl
example : accepts ⟨true,false⟩ (descriptor "false") = false := by kernel_rfl
example : accepts ⟨true,false⟩ (descriptor "true" ++ ";assert.sameValue(typeof AsyncGeneratorPrototype.next,'function')") =
    false := by kernel_rfl
example : accepts ⟨true,false⟩ (base ++ "verifyProperty(AsyncGeneratorPrototype,'constructor'," ++
  "{value:g,enumerable:false,writable:false,configurable:true})") = false := by kernel_rfl
example : accepts ⟨true,false⟩ (base ++ "verifyProperty(AsyncGeneratorPrototype,Symbol.toStringTag," ++
  "{value:'Generator',enumerable:false,writable:false,configurable:true})") = false := by kernel_rfl


end JsProof.Test262.AsyncMeta.Tests

#print axioms JsProof.Test262.AsyncMeta.identityMethod
#print axioms JsProof.Test262.AsyncMeta.selfKey
#print axioms JsProof.Test262.AsyncMeta.asyncIterator
#print axioms JsProof.Test262.AsyncMeta.baseObject
#print axioms JsProof.Test262.AsyncMeta.prototype
#print axioms JsProof.Test262.AsyncMeta.heap
#print axioms JsProof.Test262.AsyncMeta.initial
#print axioms JsProof.Test262.AsyncMeta.constructor_graph
#print axioms JsProof.Test262.AsyncMeta.base_capabilities
#print axioms JsProof.Test262.AsyncMeta.ordinary_metadata
#print axioms JsProof.Test262.AsyncMeta.inherited_identity
#print axioms JsProof.Test262.AsyncMeta.fresh
#print axioms JsProof.Test262.AsyncMeta.Policy
#print axioms JsProof.Test262.AsyncMeta.Policy.helpers
#print axioms JsProof.Test262.AsyncMeta.compiles
#print axioms JsProof.Test262.AsyncMeta.dynamic
#print axioms JsProof.Test262.AsyncMeta.usesProbe
#print axioms JsProof.Test262.AsyncMeta.Statement
#print axioms JsProof.Test262.AsyncMeta.Statement.hoisted
#print axioms JsProof.Test262.AsyncMeta.Statement.commands
#print axioms JsProof.Test262.AsyncMeta.Input
#print axioms JsProof.Test262.AsyncMeta.Input.allocate
#print axioms JsProof.Test262.AsyncMeta.inputs
#print axioms JsProof.Test262.AsyncMeta.callSelf
#print axioms JsProof.Test262.AsyncMeta.compareAll
#print axioms JsProof.Test262.AsyncMeta.loopBinding
#print axioms JsProof.Test262.AsyncMeta.loopCheck
#print axioms JsProof.Test262.AsyncMeta.Program
#print axioms JsProof.Test262.AsyncMeta.Program.commands
#print axioms JsProof.Test262.AsyncMeta.Program.policy
#print axioms JsProof.Test262.AsyncMeta.Program.observes
#print axioms JsProof.Test262.AsyncMeta.Program.run
#print axioms JsProof.Test262.AsyncMeta.Program.check
#print axioms JsProof.Test262.AsyncMeta.exact_receiver
#print axioms JsProof.Test262.AsyncMeta.same_receivers
#print axioms JsProof.Test262.AsyncMeta.inputs_count
#print axioms JsProof.Test262.AsyncMeta.ObservedLoop
#print axioms JsProof.Test262.AsyncMeta.loop_iff
#print axioms JsProof.Test262.AsyncMeta.Success
#print axioms JsProof.Test262.AsyncMeta.check_iff
#print axioms JsProof.Test262.AsyncMeta.unique
#print axioms JsProof.Test262.AsyncMeta.separated
#print axioms JsProof.Test262.AsyncMeta.DataTrial
#print axioms JsProof.Test262.AsyncMeta.checked
#print axioms JsProof.Test262.AsyncMeta.Kind
#print axioms JsProof.Test262.AsyncMeta.Token
#print axioms JsProof.Test262.AsyncMeta.Tokens
#print axioms JsProof.Test262.AsyncMeta.Reader
#print axioms JsProof.Test262.AsyncMeta.convert
#print axioms JsProof.Test262.AsyncMeta.bigTail
#print axioms JsProof.Test262.AsyncMeta.decimalBig
#print axioms JsProof.Test262.AsyncMeta.scan
#print axioms JsProof.Test262.AsyncMeta.lexAll
#print axioms JsProof.Test262.AsyncMeta.take
#print axioms JsProof.Test262.AsyncMeta.word
#print axioms JsProof.Test262.AsyncMeta.binding
#print axioms JsProof.Test262.AsyncMeta.literal
#print axioms JsProof.Test262.AsyncMeta.property
#print axioms JsProof.Test262.AsyncMeta.finish
#print axioms JsProof.Test262.AsyncMeta.endAssertion
#print axioms JsProof.Test262.AsyncMeta.asyncPrefix
#print axioms JsProof.Test262.AsyncMeta.safeName
#print axioms JsProof.Test262.AsyncMeta.admitted
#print axioms JsProof.Test262.AsyncMeta.strings
#print axioms JsProof.Test262.AsyncMeta.ctor
#print axioms JsProof.Test262.AsyncMeta.dynamicTerm
#print axioms JsProof.Test262.AsyncMeta.generatorLiteral
#print axioms JsProof.Test262.AsyncMeta.constructorBinding
#print axioms JsProof.Test262.AsyncMeta.atom
#print axioms JsProof.Test262.AsyncMeta.suffix
#print axioms JsProof.Test262.AsyncMeta.expression
#print axioms JsProof.Test262.AsyncMeta.term
#print axioms JsProof.Test262.AsyncMeta.separate_source
#print axioms JsProof.Test262.AsyncMeta.boolToken
#print axioms JsProof.Test262.AsyncMeta.Expected
#print axioms JsProof.Test262.AsyncMeta.expectation
#print axioms JsProof.Test262.AsyncMeta.verify
#print axioms JsProof.Test262.AsyncMeta.throwsCheck
#print axioms JsProof.Test262.AsyncMeta.assertion
#print axioms JsProof.Test262.AsyncMeta.statement
#print axioms JsProof.Test262.AsyncMeta.receiver
#print axioms JsProof.Test262.AsyncMeta.array
#print axioms JsProof.Test262.AsyncMeta.loop
#print axioms JsProof.Test262.AsyncMeta.remaining
#print axioms JsProof.Test262.AsyncMeta.parse
#print axioms JsProof.Test262.AsyncMeta.safeTerm
#print axioms JsProof.Test262.AsyncMeta.safe
#print axioms JsProof.Test262.AsyncMeta.no_resume
#print axioms JsProof.Test262.AsyncMeta.check
#print axioms JsProof.Test262.AsyncMeta.check_exact
#print axioms JsProof.Test262.AsyncMeta.Pass
#print axioms JsProof.Test262.AsyncMeta.pass
#print axioms JsProof.Test262.AsyncMeta.policy_unique
#print axioms JsProof.Test262.AsyncMeta.Pass.observed
