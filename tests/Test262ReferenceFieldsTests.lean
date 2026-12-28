import Test262ReferenceFields
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

namespace JsProof.Test262.ReferenceFields.Tests

def test (s : String) : Bool :=
  match lex s with
  | .error _ => false
  | .ok ts => match parse ts with
    | none => false
    | some p => check p

def legacy (field expected : String) :=
  "function FooObj(){};FooObj.prototype.prop='x';var foo=new FooObj;" ++
  "foo.prop='own';var foo__=new FooObj;if(foo__" ++ field ++ "!=='" ++ expected ++
  "'){throw new Test262Error('failed'+(foo__" ++ field ++ "));}"

theorem inherited : test (legacy "['prop']" "x") = true := by kernel_rfl

theorem shadowed : test (legacy ".prop" "own") = false := by kernel_rfl

theorem numeric : test ("var __map={5:11};" ++
    "if(__map['5']!==11){throw new Test262Error('bad'+(__map['5']));}") = true := by kernel_rfl

theorem mixed : test ("var __map={'6':'six'};assert.sameValue(__map[6],'six','probe');") =
    true := by kernel_rfl

theorem dynamic : test "var __map={shape:1};assert.sameValue(__map[shape],1,'bad');" =
    false := by kernel_rfl

theorem shared : test "var obj=new Object();var objRef=obj;obj.oneProperty=-1;assert.sameValue(objRef.oneProperty,-1,'shared');" = true := by kernel_rfl

theorem fresh : test "var obj={};var objRef={};obj.oneProperty=1;assert.sameValue(objRef.oneProperty,1,'wrong');" = false := by kernel_rfl

theorem parameter : test ("var n={};var m=n;function populateAge(person){person.age=50;}" ++
    "populateAge(m);assert.sameValue(n.age,50,'object');") = true := by kernel_rfl

theorem keyOnly : test "var o={eval:9};" = true := by kernel_rfl

theorem noEval : test "var o={eval:9};eval('1');" = false := by kernel_rfl

theorem noPrototype : test "var o={__proto__:9};" = false := by kernel_rfl

theorem noDuplicate : test "function FooObj(){};function FooObj(){};var o={eval:9};" =
    false := by kernel_rfl

end JsProof.Test262.ReferenceFields.Tests

#print axioms JsProof.Test262.ReferenceFields.World
#print axioms JsProof.Test262.ReferenceFields.Digit
#print axioms JsProof.Test262.ReferenceFields.Digit.n
#print axioms JsProof.Test262.ReferenceFields.Digit.text
#print axioms JsProof.Test262.ReferenceFields.formatted
#print axioms JsProof.Test262.ReferenceFields.Label
#print axioms JsProof.Test262.ReferenceFields.Label.key
#print axioms JsProof.Test262.ReferenceFields.index_uses_number
#print axioms JsProof.Test262.ReferenceFields.hooks
#print axioms JsProof.Test262.ReferenceFields.get
#print axioms JsProof.Test262.ReferenceFields.write
#print axioms JsProof.Test262.ReferenceFields.CheckedGet
#print axioms JsProof.Test262.ReferenceFields.CheckedSet
#print axioms JsProof.Test262.ReferenceFields.get_iff
#print axioms JsProof.Test262.ReferenceFields.write_iff
#print axioms JsProof.Test262.ReferenceFields.index_alias
#print axioms JsProof.Test262.ReferenceFields.empty
#print axioms JsProof.Test262.ReferenceFields.construct
#print axioms JsProof.Test262.ReferenceFields.constructed
#print axioms JsProof.Test262.ReferenceFields.Definition
#print axioms JsProof.Test262.ReferenceFields.Root
#print axioms JsProof.Test262.ReferenceFields.Init
#print axioms JsProof.Test262.ReferenceFields.Check
#print axioms JsProof.Test262.ReferenceFields.Command
#print axioms JsProof.Test262.ReferenceFields.Program
#print axioms JsProof.Test262.ReferenceFields.functions
#print axioms JsProof.Test262.ReferenceFields.declarations
#print axioms JsProof.Test262.ReferenceFields.initial
#print axioms JsProof.Test262.ReferenceFields.literal
#print axioms JsProof.Test262.ReferenceFields.Init.right
#print axioms JsProof.Test262.ReferenceFields.location
#print axioms JsProof.Test262.ReferenceFields.view
#print axioms JsProof.Test262.ReferenceFields.classify
#print axioms JsProof.Test262.ReferenceFields.call
#print axioms JsProof.Test262.ReferenceFields.passes
#print axioms JsProof.Test262.ReferenceFields.State
#print axioms JsProof.Test262.ReferenceFields.step
#print axioms JsProof.Test262.ReferenceFields.steps
#print axioms JsProof.Test262.ReferenceFields.run
#print axioms JsProof.Test262.ReferenceFields.check
#print axioms JsProof.Test262.ReferenceFields.Step
#print axioms JsProof.Test262.ReferenceFields.Steps
#print axioms JsProof.Test262.ReferenceFields.step_iff
#print axioms JsProof.Test262.ReferenceFields.steps_iff
#print axioms JsProof.Test262.ReferenceFields.Ran
#print axioms JsProof.Test262.ReferenceFields.run_iff
#print axioms JsProof.Test262.ReferenceFields.Ran.unique
#print axioms JsProof.Test262.ReferenceFields.Ran.at_cut
#print axioms JsProof.Test262.ReferenceFields.check_iff
#print axioms JsProof.Test262.ReferenceFields.found
#print axioms JsProof.Test262.ReferenceFields.binding
#print axioms JsProof.Test262.ReferenceFields.alias
#print axioms JsProof.Test262.ReferenceFields.shadow
#print axioms JsProof.Test262.ReferenceFields.parameter
#print axioms JsProof.Test262.ReferenceFields.Tokens
#print axioms JsProof.Test262.ReferenceFields.lex
#print axioms JsProof.Test262.ReferenceFields.Read.localName
#print axioms JsProof.Test262.ReferenceFields.Read.fields
#print axioms JsProof.Test262.ReferenceFields.Read.label
#print axioms JsProof.Test262.ReferenceFields.Read.keyExpr
#print axioms JsProof.Test262.ReferenceFields.Read.spelling
#print axioms JsProof.Test262.ReferenceFields.Read.value
#print axioms JsProof.Test262.ReferenceFields.Read.entries
#print axioms JsProof.Test262.ReferenceFields.Read.initializer
#print axioms JsProof.Test262.ReferenceFields.Read.definition
#print axioms JsProof.Test262.ReferenceFields.Read.root
#print axioms JsProof.Test262.ReferenceFields.Read.test
#print axioms JsProof.Test262.ReferenceFields.Read.optional
#print axioms JsProof.Test262.ReferenceFields.Read.command
#print axioms JsProof.Test262.ReferenceFields.Read.commands
#print axioms JsProof.Test262.ReferenceFields.Read.observed
#print axioms JsProof.Test262.ReferenceFields.parse
#print axioms JsProof.Test262.ReferenceFields.parse_iff
#print axioms JsProof.Test262.ReferenceFields.Pass
#print axioms JsProof.Test262.ReferenceFields.pass_both
#print axioms JsProof.Test262.ReferenceFields.replay
#print axioms JsProof.Test262.ReferenceFields.Tests.inherited
#print axioms JsProof.Test262.ReferenceFields.Tests.shadowed
#print axioms JsProof.Test262.ReferenceFields.Tests.numeric
#print axioms JsProof.Test262.ReferenceFields.Tests.mixed
#print axioms JsProof.Test262.ReferenceFields.Tests.dynamic
#print axioms JsProof.Test262.ReferenceFields.Tests.shared
#print axioms JsProof.Test262.ReferenceFields.Tests.fresh
#print axioms JsProof.Test262.ReferenceFields.Tests.parameter
#print axioms JsProof.Test262.ReferenceFields.Tests.keyOnly
#print axioms JsProof.Test262.ReferenceFields.Tests.noEval
#print axioms JsProof.Test262.ReferenceFields.Tests.noPrototype
#print axioms JsProof.Test262.ReferenceFields.Tests.noDuplicate
