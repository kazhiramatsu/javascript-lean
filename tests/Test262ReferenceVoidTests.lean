import Test262ReferenceVoid
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

namespace JsProof.Test262.ReferenceVoid.Tests

def test (s : String) : Bool :=
  match lex s with
  | .error _ => false
  | .ok ts => match parse ts with
    | none => false
    | some p => check p

def omitted (suffix : String) :=
  "function test(arg){if(typeof(arg)!=='undefined'){" ++
    "throw new Test262Error('failure'+(typeof(arg)));}}test(" ++ suffix ++ ");"

theorem noInput : test (omitted "") = true := by kernel_rfl

theorem provided : test (omitted "1") = false := by kernel_rfl

theorem noDiagnostic : test (
    "if(!(typeof(undefined)==='undefined')){ERROR('a'+(typeof(undefined)));}" ++
    "if(!(typeof(void 0)==='undefined')){ERROR('b'+(typeof(void 0)));}" ++
    "if(!(undefined===void 0)){ERROR('c');}") = true := by kernel_rfl

theorem bare : test "var /*retain*/ undefined;" = true := by kernel_rfl

theorem shadow : test "var undefined = 1;" = false := by kernel_rfl

theorem loose : singleCheck .locked = true := by kernel_rfl

theorem strict : run (fun _ => none) true .locked = none := by kernel_rfl

theorem value : completion true .bindNull = GeneratorMeta.str "use strict" := by kernel_rfl

theorem noInherited :
    test ("if((new Object()).newProperty!==undefined){" ++
      "throw new Test262Error('c'+((new Object()).newProperty));}") = true := by kernel_rfl

def params (sep : String) :=
  "function test1(x){return" ++ sep ++ "x;}if(!(test1()===void 0)){" ++
  "throw new Test262Error('first'+(test1()));}function test2(){}" ++
  "if(!(test2()===void 0)){throw new Test262Error('next'+(test2()));}"

theorem invoked : test (params " ") = true := by kernel_rfl

theorem restricted : test (params "/*\n*/") = false := by kernel_rfl

theorem suffix : test (params " " ++ "ERROR('bad');") = false := by kernel_rfl

end JsProof.Test262.ReferenceVoid.Tests

#print axioms JsProof.Test262.ReferenceVoid.World
#print axioms JsProof.Test262.ReferenceVoid.Branch
#print axioms JsProof.Test262.ReferenceVoid.branch
#print axioms JsProof.Test262.ReferenceVoid.equal
#print axioms JsProof.Test262.ReferenceVoid.skipped
#print axioms JsProof.Test262.ReferenceVoid.discard
#print axioms JsProof.Test262.ReferenceVoid.typeOf
#print axioms JsProof.Test262.ReferenceVoid.voidChecks
#print axioms JsProof.Test262.ReferenceVoid.install
#print axioms JsProof.Test262.ReferenceVoid.pair
#print axioms JsProof.Test262.ReferenceVoid.single
#print axioms JsProof.Test262.ReferenceVoid.Body
#print axioms JsProof.Test262.ReferenceVoid.Body.name
#print axioms JsProof.Test262.ReferenceVoid.Body.id
#print axioms JsProof.Test262.ReferenceVoid.Body.formals
#print axioms JsProof.Test262.ReferenceVoid.Body.eval
#print axioms JsProof.Test262.ReferenceVoid.call
#print axioms JsProof.Test262.ReferenceVoid.returns
#print axioms JsProof.Test262.ReferenceVoid.missing
#print axioms JsProof.Test262.ReferenceVoid.noActual
#print axioms JsProof.Test262.ReferenceVoid.identity
#print axioms JsProof.Test262.ReferenceVoid.body_results
#print axioms JsProof.Test262.ReferenceVoid.called
#print axioms JsProof.Test262.ReferenceVoid.fresh_read
#print axioms JsProof.Test262.ReferenceVoid.Program
#print axioms JsProof.Test262.ReferenceVoid.Program.sloppy
#print axioms JsProof.Test262.ReferenceVoid.Program.declaration
#print axioms JsProof.Test262.ReferenceVoid.execute
#print axioms JsProof.Test262.ReferenceVoid.run
#print axioms JsProof.Test262.ReferenceVoid.final
#print axioms JsProof.Test262.ReferenceVoid.completion
#print axioms JsProof.Test262.ReferenceVoid.retained
#print axioms JsProof.Test262.ReferenceVoid.read_only
#print axioms JsProof.Test262.ReferenceVoid.projected
#print axioms JsProof.Test262.ReferenceVoid.completed
#print axioms JsProof.Test262.ReferenceVoid.checked_iff
#print axioms JsProof.Test262.ReferenceVoid.Tokens
#print axioms JsProof.Test262.ReferenceVoid.lex
#print axioms JsProof.Test262.ReferenceVoid.Read.declaration
#print axioms JsProof.Test262.ReferenceVoid.Read.test
#print axioms JsProof.Test262.ReferenceVoid.Read.tests
#print axioms JsProof.Test262.ReferenceVoid.Read.checked
#print axioms JsProof.Test262.ReferenceVoid.Read.missing
#print axioms JsProof.Test262.ReferenceVoid.Read.absent
#print axioms JsProof.Test262.ReferenceVoid.Read.operand
#print axioms JsProof.Test262.ReferenceVoid.Read.negated
#print axioms JsProof.Test262.ReferenceVoid.Read.errorArg
#print axioms JsProof.Test262.ReferenceVoid.Read.checkType
#print axioms JsProof.Test262.ReferenceVoid.Read.checks
#print axioms JsProof.Test262.ReferenceVoid.Read.script
#print axioms JsProof.Test262.ReferenceVoid.parse
#print axioms JsProof.Test262.ReferenceVoid.parse_iff
#print axioms JsProof.Test262.ReferenceVoid.succeeds
#print axioms JsProof.Test262.ReferenceVoid.check
#print axioms JsProof.Test262.ReferenceVoid.singleCheck
#print axioms JsProof.Test262.ReferenceVoid.Executes
#print axioms JsProof.Test262.ReferenceVoid.succeeds_iff
#print axioms JsProof.Test262.ReferenceVoid.Pass
#print axioms JsProof.Test262.ReferenceVoid.pass
#print axioms JsProof.Test262.ReferenceVoid.pass_both
#print axioms JsProof.Test262.ReferenceVoid.pass_sloppy
#print axioms JsProof.Test262.ReferenceVoid.replay
#print axioms JsProof.Test262.ReferenceVoid.Tests.noInput
#print axioms JsProof.Test262.ReferenceVoid.Tests.provided
#print axioms JsProof.Test262.ReferenceVoid.Tests.noDiagnostic
#print axioms JsProof.Test262.ReferenceVoid.Tests.bare
#print axioms JsProof.Test262.ReferenceVoid.Tests.shadow
#print axioms JsProof.Test262.ReferenceVoid.Tests.loose
#print axioms JsProof.Test262.ReferenceVoid.Tests.strict
#print axioms JsProof.Test262.ReferenceVoid.Tests.value
#print axioms JsProof.Test262.ReferenceVoid.Tests.noInherited
#print axioms JsProof.Test262.ReferenceVoid.Tests.invoked
#print axioms JsProof.Test262.ReferenceVoid.Tests.restricted
#print axioms JsProof.Test262.ReferenceVoid.Tests.suffix
