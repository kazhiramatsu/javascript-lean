import Test262AnnexResolution
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 42000
set_option maxHeartbeats 6000000

namespace JsProof.Test262.AnnexResolution.Tests

def accepted (src : String) : Bool :=
  match lex src with
  | .ok ts => match parse ts with
    | some task => check task
    | none => false
  | .error _ => false

def attemptInput (v : String) :=
  "var err;eval('if(true)function f(){}');try{f;}catch(exception){err=exception;}" ++
    "assert.sameValue(err," ++ v ++ ");"

def catchInput (part : String) :=
  "try{throw null;}catch(err){eval('function'+' err( ){}');eval('function *err(){}');" ++
    "eval('async function err(){}');eval('" ++ part ++ "');" ++
    "eval('var err;');eval('for(var err;false;){}');eval('for(var err in []){}');" ++
    "eval('for(var err of []){}');}"

theorem read : accepted (attemptInput "undefined") = true := by kernel_rfl
theorem nested : accepted (catchInput "async function * err(){}") = true := by kernel_rfl
theorem wrong_assertion : accepted (attemptInput "'undefined'") = false := by kernel_rfl
theorem wrong_async : accepted (catchInput "async function err(){}") = false := by kernel_rfl
theorem restricted : accepted (catchInput "async\\nfunction *err(){}") = false := by kernel_rfl
theorem extra_inner : accepted (catchInput "async function*err(){}err=4;") = false := by kernel_rfl
theorem extra_outer : accepted (attemptInput "undefined" ++ "f();") = false := by kernel_rfl
theorem getter_is_unsupported :
    readF {globals := {properties := [(GeneratorMeta.key "f", .accessor none none false true)]}} =
      none := by kernel_rfl
theorem previous_missing :
    TryFlow.run .undef readF (some remember) none initial =
      some (.normal (some (reference initial).1),
        { (reference initial).2 with
          globals := initial.globals.put (GeneratorMeta.key "err")
            (.data (reference initial).1 true true false) }) := by kernel_rfl

end JsProof.Test262.AnnexResolution.Tests

#print axioms JsProof.Test262.AnnexResolution.reference
#print axioms JsProof.Test262.AnnexResolution.readF
#print axioms JsProof.Test262.AnnexResolution.remember
#print axioms JsProof.Test262.AnnexResolution.bypassed
#print axioms JsProof.Test262.AnnexResolution.caught
#print axioms JsProof.Test262.AnnexResolution.errDesc
#print axioms JsProof.Test262.AnnexResolution.instantiate
#print axioms JsProof.Test262.AnnexResolution.initial
#print axioms JsProof.Test262.AnnexResolution.prepared
#print axioms JsProof.Test262.AnnexResolution.installed
#print axioms JsProof.Test262.AnnexResolution.fresh
#print axioms JsProof.Test262.AnnexResolution.installed_script
#print axioms JsProof.Test262.AnnexResolution.attempt
#print axioms JsProof.Test262.AnnexResolution.resolved
#print axioms JsProof.Test262.AnnexResolution.Kind
#print axioms JsProof.Test262.AnnexResolution.Header
#print axioms JsProof.Test262.AnnexResolution.Declaration
#print axioms JsProof.Test262.AnnexResolution.asyncParent
#print axioms JsProof.Test262.AnnexResolution.streamParent
#print axioms JsProof.Test262.AnnexResolution.streamProto
#print axioms JsProof.Test262.AnnexResolution.caller
#print axioms JsProof.Test262.AnnexResolution.allocate
#print axioms JsProof.Test262.AnnexResolution.canFunction
#print axioms JsProof.Test262.AnnexResolution.installFunction
#print axioms JsProof.Test262.AnnexResolution.array
#print axioms JsProof.Test262.AnnexResolution.arrayHeap
#print axioms JsProof.Test262.AnnexResolution.noIterations
#print axioms JsProof.Test262.AnnexResolution.zero_cases
#print axioms JsProof.Test262.AnnexResolution.no_key
#print axioms JsProof.Test262.AnnexResolution.no_item
#print axioms JsProof.Test262.AnnexResolution.step
#print axioms JsProof.Test262.AnnexResolution.preserve
#print axioms JsProof.Test262.AnnexResolution.declared
#print axioms JsProof.Test262.AnnexResolution.Layer
#print axioms JsProof.Test262.AnnexResolution.run
#print axioms JsProof.Test262.AnnexResolution.Trace
#print axioms JsProof.Test262.AnnexResolution.run_iff
#print axioms JsProof.Test262.AnnexResolution.Trace.still
#print axioms JsProof.Test262.AnnexResolution.Trace.unique
#print axioms JsProof.Test262.AnnexResolution.variables
#print axioms JsProof.Test262.AnnexResolution.update
#print axioms JsProof.Test262.AnnexResolution.afterOrdinary
#print axioms JsProof.Test262.AnnexResolution.afterGenerator
#print axioms JsProof.Test262.AnnexResolution.afterAsync
#print axioms JsProof.Test262.AnnexResolution.afterStream
#print axioms JsProof.Test262.AnnexResolution.calls
#print axioms JsProof.Test262.AnnexResolution.replacements
#print axioms JsProof.Test262.AnnexResolution.finalId
#print axioms JsProof.Test262.AnnexResolution.final_binding
#print axioms JsProof.Test262.AnnexResolution.trace
#print axioms JsProof.Test262.AnnexResolution.handling
#print axioms JsProof.Test262.AnnexResolution.thrown
#print axioms JsProof.Test262.AnnexResolution.caught_calls
#print axioms JsProof.Test262.AnnexResolution.catch_only
#print axioms JsProof.Test262.AnnexResolution.declaration
#print axioms JsProof.Test262.AnnexResolution.many
#print axioms JsProof.Test262.AnnexResolution.decode
#print axioms JsProof.Test262.AnnexResolution.Bodies
#print axioms JsProof.Test262.AnnexResolution.decoded
#print axioms JsProof.Test262.AnnexResolution.Bodies.length
#print axioms JsProof.Test262.AnnexResolution.Input
#print axioms JsProof.Test262.AnnexResolution.source
#print axioms JsProof.Test262.AnnexResolution.Program
#print axioms JsProof.Test262.AnnexResolution.compile
#print axioms JsProof.Test262.AnnexResolution.parse
#print axioms JsProof.Test262.AnnexResolution.Linked
#print axioms JsProof.Test262.AnnexResolution.linked
#print axioms JsProof.Test262.AnnexResolution.check
#print axioms JsProof.Test262.AnnexResolution.Observed
#print axioms JsProof.Test262.AnnexResolution.check_iff
#print axioms JsProof.Test262.AnnexResolution.Observed.caught_sources
#print axioms JsProof.Test262.AnnexResolution.lex
#print axioms JsProof.Test262.AnnexResolution.Pass
#print axioms JsProof.Test262.AnnexResolution.pass_sloppy
#print axioms JsProof.Test262.AnnexResolution.replay
#print axioms JsProof.Test262.AnnexResolution.no_strict
#print axioms JsProof.Test262.AnnexResolution.Pass.argument
#print axioms JsProof.Test262.AnnexResolution.Tests.read
#print axioms JsProof.Test262.AnnexResolution.Tests.nested
#print axioms JsProof.Test262.AnnexResolution.Tests.wrong_assertion
#print axioms JsProof.Test262.AnnexResolution.Tests.wrong_async
#print axioms JsProof.Test262.AnnexResolution.Tests.restricted
#print axioms JsProof.Test262.AnnexResolution.Tests.extra_inner
#print axioms JsProof.Test262.AnnexResolution.Tests.extra_outer
#print axioms JsProof.Test262.AnnexResolution.Tests.getter_is_unsupported
#print axioms JsProof.Test262.AnnexResolution.Tests.previous_missing
