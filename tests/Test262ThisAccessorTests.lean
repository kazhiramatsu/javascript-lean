import Test262ThisAccessor
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

namespace JsProof.Test262.ThisAccessor.Tests

def test (s : String) (strict := false) : Bool :=
  match lex s with
  | .error _ => false
  | .ok ts => match parse ts with
    | none => false
    | some p => succeeds strict p


def compareFoo := "assert.sameValue(o.foo,o);"
def compareX := "assert.sameValue(x,o);"
def failed := "if(o.foo!==o){throw 'mismatch';}"
def bare := "var o={get foo(){return this;}}"
def initialized := "var x=41;var o={set foo(stuff){x=this;}}\n"
def explicit := "var o={};Object.defineProperty(o,'foo',{get:function(){'use strict';return this;}});"
def second := "var o={};var x=9;Object.defineProperty(o,'foo',{set:function(stuff){x=this;}});"
def inheritedX := "Object.defineProperty(Object.prototype,'x',{get:function(){return this;}});"
def typed := "Object.defineProperty(Object.prototype,'x',{get:function(){'use strict';return this;}});"

example : test (bare ++ "\n" ++ compareFoo) = true := by kernel_rfl
example : test ("'use strict';" ++ bare ++ "\n" ++ failed) = true := by kernel_rfl
example : test (bare ++ compareFoo) = false := by kernel_rfl
example : test (bare ++ ";\n" ++ compareFoo) true = true := by kernel_rfl
example : test (initialized ++ "o.foo=13;" ++ compareX) = true := by kernel_rfl
example : test (initialized ++ "o.foo=3;if(x!==o){throw 'bad';}") true = true := by kernel_rfl
example : test (initialized ++ compareX) = false := by kernel_rfl
example : test (initialized ++ "o.foo=12;" ++ compareFoo) = false := by kernel_rfl
example : test (explicit ++ compareFoo) = true := by kernel_rfl
example : test (explicit ++ failed) true = true := by kernel_rfl
example : test (second ++ "o.foo=0;" ++ compareX) = true := by kernel_rfl
example : test (second ++ "o.foo=8;if(x!==o){throw 'bad';}") true = true := by kernel_rfl
example : test ("var o={get foo(){return\nthis;}};" ++ compareFoo) = false := by kernel_rfl
example : test ("var o={get foo(){return this;}};o.foo=1;" ++ compareFoo) = false := by kernel_rfl
example : test (inheritedX ++ "assert((7).x==7);") = true := by kernel_rfl
example : test (inheritedX ++ "assert.sameValue((7).x==1,false);assert((7).x==7);") true = true := by kernel_rfl
example : test (inheritedX ++ "assert.sameValue((7).x==1,false);assert((7).x==7);") = true := by kernel_rfl
example : test (inheritedX ++ "assert((7).x===7);") true = true := by kernel_rfl
example : test (inheritedX ++ "assert((7).x===7);") = false := by kernel_rfl
example : test (inheritedX ++ "assert.sameValue((7).x===7,false);assert.sameValue(typeof (7).x,'object');") = true := by kernel_rfl
example : test (inheritedX ++ "assert.sameValue(typeof (7).x,'object');") true = false := by kernel_rfl
example : test (typed ++ "assert.sameValue(typeof (7).x,'number');") = true := by kernel_rfl
example : test (typed ++ "assert((7).x==11);") = false := by kernel_rfl
example : test (inheritedX ++ "assert((7).x);") = false := by kernel_rfl
example : test (inheritedX ++ "assert((7).x==7);x;") = false := by kernel_rfl
example : test inheritedX = false := by kernel_rfl


end JsProof.Test262.ThisAccessor.Tests

#print axioms JsProof.Test262.ThisAccessor.Op
#print axioms JsProof.Test262.ThisAccessor.Source
#print axioms JsProof.Test262.ThisAccessor.fields
#print axioms JsProof.Test262.ThisAccessor.desc
#print axioms JsProof.Test262.ThisAccessor.definition
#print axioms JsProof.Test262.ThisAccessor.global
#print axioms JsProof.Test262.ThisAccessor.freshObject
#print axioms JsProof.Test262.ThisAccessor.base
#print axioms JsProof.Test262.ThisAccessor.Source.slot
#print axioms JsProof.Test262.ThisAccessor.Source.location
#print axioms JsProof.Test262.ThisAccessor.functionName
#print axioms JsProof.Test262.ThisAccessor.typed
#print axioms JsProof.Test262.ThisAccessor.Start
#print axioms JsProof.Test262.ThisAccessor.setup
#print axioms JsProof.Test262.ThisAccessor.initialValue
#print axioms JsProof.Test262.ThisAccessor.installed
#print axioms JsProof.Test262.ThisAccessor.created
#print axioms JsProof.Test262.ThisAccessor.boxing
#print axioms JsProof.Test262.ThisAccessor.active
#print axioms JsProof.Test262.ThisAccessor.Calls
#print axioms JsProof.Test262.ThisAccessor.handler
#print axioms JsProof.Test262.ThisAccessor.getter
#print axioms JsProof.Test262.ThisAccessor.setter
#print axioms JsProof.Test262.ThisAccessor.reads
#print axioms JsProof.Test262.ThisAccessor.writes
#print axioms JsProof.Test262.ThisAccessor.change
#print axioms JsProof.Test262.ThisAccessor.effect
#print axioms JsProof.Test262.ThisAccessor.original
#print axioms JsProof.Test262.ThisAccessor.mutation
#print axioms JsProof.Test262.ThisAccessor.allowed
#print axioms JsProof.Test262.ThisAccessor.Access
#print axioms JsProof.Test262.ThisAccessor.retrieve
#print axioms JsProof.Test262.ThisAccessor.ReadNumber
#print axioms JsProof.Test262.ThisAccessor.retrieve_iff
#print axioms JsProof.Test262.ThisAccessor.ReadNumber.get
#print axioms JsProof.Test262.ThisAccessor.ReadNumber.strict_frame
#print axioms JsProof.Test262.ThisAccessor.ReadNumber.second_box
#print axioms JsProof.Test262.ThisAccessor.Compare
#print axioms JsProof.Test262.ThisAccessor.Expected
#print axioms JsProof.Test262.ThisAccessor.Expected.value
#print axioms JsProof.Test262.ThisAccessor.Query
#print axioms JsProof.Test262.ThisAccessor.toNumber
#print axioms JsProof.Test262.ThisAccessor.inspect
#print axioms JsProof.Test262.ThisAccessor.numeric
#print axioms JsProof.Test262.ThisAccessor.Numeric
#print axioms JsProof.Test262.ThisAccessor.numeric_iff
#print axioms JsProof.Test262.ThisAccessor.Numeric.exact_receiver
#print axioms JsProof.Test262.ThisAccessor.sequence
#print axioms JsProof.Test262.ThisAccessor.Operations
#print axioms JsProof.Test262.ThisAccessor.sequence_iff
#print axioms JsProof.Test262.ThisAccessor.unused
#print axioms JsProof.Test262.ThisAccessor.observe
#print axioms JsProof.Test262.ThisAccessor.observed
#print axioms JsProof.Test262.ThisAccessor.Client
#print axioms JsProof.Test262.ThisAccessor.Program
#print axioms JsProof.Test262.ThisAccessor.Program.mode
#print axioms JsProof.Test262.ThisAccessor.sameObject
#print axioms JsProof.Test262.ThisAccessor.run
#print axioms JsProof.Test262.ThisAccessor.Runs
#print axioms JsProof.Test262.ThisAccessor.same
#print axioms JsProof.Test262.ThisAccessor.run_iff
#print axioms JsProof.Test262.ThisAccessor.lex
#print axioms JsProof.Test262.ThisAccessor.initializeX
#print axioms JsProof.Test262.ThisAccessor.beginBody
#print axioms JsProof.Test262.ThisAccessor.endSource
#print axioms JsProof.Test262.ThisAccessor.readGetter
#print axioms JsProof.Test262.ThisAccessor.readSetter
#print axioms JsProof.Test262.ThisAccessor.watch
#print axioms JsProof.Test262.ThisAccessor.sourceBody
#print axioms JsProof.Test262.ThisAccessor.literalForm
#print axioms JsProof.Test262.ThisAccessor.defineFoo
#print axioms JsProof.Test262.ThisAccessor.baseNumber
#print axioms JsProof.Test262.ThisAccessor.relation
#print axioms JsProof.Test262.ThisAccessor.expected
#print axioms JsProof.Test262.ThisAccessor.query
#print axioms JsProof.Test262.ThisAccessor.loop
#print axioms JsProof.Test262.ThisAccessor.inherited
#print axioms JsProof.Test262.ThisAccessor.readProgram
#print axioms JsProof.Test262.ThisAccessor.parse
#print axioms JsProof.Test262.ThisAccessor.consumed
#print axioms JsProof.Test262.ThisAccessor.succeeds
#print axioms JsProof.Test262.ThisAccessor.check
#print axioms JsProof.Test262.ThisAccessor.Effects
#print axioms JsProof.Test262.ThisAccessor.succeeds_iff
#print axioms JsProof.Test262.ThisAccessor.check_iff
#print axioms JsProof.Test262.ThisAccessor.Pass
#print axioms JsProof.Test262.ThisAccessor.pass_both
#print axioms JsProof.Test262.ThisAccessor.pass_sloppy
#print axioms JsProof.Test262.ThisAccessor.pass_strict
#print axioms JsProof.Test262.ThisAccessor.replay
#print axioms JsProof.Test262.ThisAccessor.Pass.observes
#print axioms JsProof.Test262.ThisAccessor.Runs.setter
#print axioms JsProof.Test262.ThisAccessor.Runs.getter
#print axioms JsProof.Test262.ThisAccessor.Runs.numeric
