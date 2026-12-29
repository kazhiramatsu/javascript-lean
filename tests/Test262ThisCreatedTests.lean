import Test262ThisCreated
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

namespace JsProof.Test262.ThisCreated.Tests

def test (s : String) (strict := false) : Bool :=
  match lex s with
  | .error _ => false
  | .ok ts => match parse ts with
    | none => false
    | some p => succeeds strict p


def typedPair := "function foo(){'use strict';return typeof(this);}function bar(){return typeof(this);}"
def typedTest (x a y b : String) :=
  "assert.sameValue(foo.call(" ++ x ++ "),'" ++ a ++ "');assert.sameValue(bar.call(" ++ y ++ "),'" ++ b ++ "');"
def both := "function foobar(){}" ++ typedTest "foobar" "function" "foobar" "function"
def undef := typedTest "undefined" "undefined" "" "object"
def decl := "function f(){return this;}"
def heldDef := "var obj=new (function(){'use strict';return this;});"
def many := "assert.notSameValue((new f()),this);assert.notSameValue(typeof(new f()),'undefined');"
def once := "assert.notSameValue(obj,this);assert.notSameValue((typeof obj),'undefined');"
def branch (x : String) := "if((" ++ x ++ "===this)||(typeof " ++ x ++ "==='undefined')){throw 'fresh';}"

example : test (typedPair ++ typedTest "1" "number" "1" "object") = true := by kernel_rfl
example : test (typedPair ++ typedTest "'1'" "string" "true" "object") = true := by kernel_rfl
example : test (typedPair ++ undef) = true := by kernel_rfl
example : test (typedPair ++ undef) true = false := by kernel_rfl
example : test (typedPair ++ both) = true := by kernel_rfl
example : test (typedPair ++ both) true = true := by kernel_rfl
example : test (typedPair ++ typedTest "foobar" "function" "" "object") = false := by kernel_rfl
example : test (typedPair ++ typedTest "true" "object" "1" "object") = false := by kernel_rfl
example : test (typedPair ++ typedTest "1,1" "number" "1" "object") = false := by kernel_rfl
example : test (decl ++ many) true = true := by kernel_rfl
example : test (decl ++ branch "(new f())") = true := by kernel_rfl
example : test ("var f=function(){'use strict';return this;}\n" ++ many) = true := by kernel_rfl
example : test ("var f=function(){return this;}" ++ many) = false := by kernel_rfl
example : test ("function f(){return\nthis;}" ++ many) = false := by kernel_rfl
example : test ("function f(){'use\\x20strict';return this;}" ++ many) = false := by kernel_rfl
example : test ("function f(){return {};}" ++ many) = false := by kernel_rfl
example : test (heldDef ++ once) = true := by kernel_rfl
example : test (heldDef ++ branch "obj") true = true := by kernel_rfl
example : test (heldDef ++ many) = false := by kernel_rfl
example : test (decl ++ once) = false := by kernel_rfl
example : test (decl ++ many ++ "f();") = false := by kernel_rfl
example : test (decl ++ "if(((new f())===this)&&(typeof (new f())==='undefined')){throw 'broken';}") = false := by kernel_rfl
example : test (heldDef ++ "if((obj===this)||(typeof obj==='object')){throw 'broken';}") = false := by kernel_rfl
example : build false false false = some ⟨.object 23,.object 24,next (next installed)⟩ := by kernel_rfl
example : build true true true = some ⟨.object 23,.object 23,next installed⟩ := by kernel_rfl


end JsProof.Test262.ThisCreated.Tests

#print axioms JsProof.Test262.ThisCreated.Argument
#print axioms JsProof.Test262.ThisCreated.prepare
#print axioms JsProof.Test262.ThisCreated.argument
#print axioms JsProof.Test262.ThisCreated.Check
#print axioms JsProof.Test262.ThisCreated.Trial
#print axioms JsProof.Test262.ThisCreated.inspect
#print axioms JsProof.Test262.ThisCreated.Inspected
#print axioms JsProof.Test262.ThisCreated.inspect_iff
#print axioms JsProof.Test262.ThisCreated.omitted
#print axioms JsProof.Test262.ThisCreated.strict_receiver
#print axioms JsProof.Test262.ThisCreated.callable
#print axioms JsProof.Test262.ThisCreated.pair
#print axioms JsProof.Test262.ThisCreated.Paired
#print axioms JsProof.Test262.ThisCreated.pair_iff
#print axioms JsProof.Test262.ThisCreated.returning
#print axioms JsProof.Test262.ThisCreated.bound
#print axioms JsProof.Test262.ThisCreated.enters
#print axioms JsProof.Test262.ThisCreated.distinct
#print axioms JsProof.Test262.ThisCreated.installed
#print axioms JsProof.Test262.ThisCreated.fn
#print axioms JsProof.Test262.ThisCreated.proto
#print axioms JsProof.Test262.ThisCreated.receiver
#print axioms JsProof.Test262.ThisCreated.next
#print axioms JsProof.Test262.ThisCreated.installed_function
#print axioms JsProof.Test262.ThisCreated.Ready
#print axioms JsProof.Test262.ThisCreated.ready
#print axioms JsProof.Test262.ThisCreated.again
#print axioms JsProof.Test262.ThisCreated.create
#print axioms JsProof.Test262.ThisCreated.create_exact
#print axioms JsProof.Test262.ThisCreated.two_fresh
#print axioms JsProof.Test262.ThisCreated.same
#print axioms JsProof.Test262.ThisCreated.reread
#print axioms JsProof.Test262.ThisCreated.finish
#print axioms JsProof.Test262.ThisCreated.build
#print axioms JsProof.Test262.ThisCreated.short_circuit
#print axioms JsProof.Test262.ThisCreated.produced
#print axioms JsProof.Test262.ThisCreated.build_exact
#print axioms JsProof.Test262.ThisCreated.identity
#print axioms JsProof.Test262.ThisCreated.Program
#print axioms JsProof.Test262.ThisCreated.held
#print axioms JsProof.Test262.ThisCreated.Program.count
#print axioms JsProof.Test262.ThisCreated.run
#print axioms JsProof.Test262.ThisCreated.Runs
#print axioms JsProof.Test262.ThisCreated.run_iff
#print axioms JsProof.Test262.ThisCreated.Runs.unique
#print axioms JsProof.Test262.ThisCreated.Runs.created
#print axioms JsProof.Test262.ThisCreated.lex
#print axioms JsProof.Test262.ThisCreated.sibling
#print axioms JsProof.Test262.ThisCreated.extra
#print axioms JsProof.Test262.ThisCreated.argumentAt
#print axioms JsProof.Test262.ThisCreated.observe
#print axioms JsProof.Test262.ThisCreated.typed
#print axioms JsProof.Test262.ThisCreated.setup
#print axioms JsProof.Test262.ThisCreated.value
#print axioms JsProof.Test262.ThisCreated.notSame
#print axioms JsProof.Test262.ThisCreated.asserted
#print axioms JsProof.Test262.ThisCreated.created
#print axioms JsProof.Test262.ThisCreated.readProgram
#print axioms JsProof.Test262.ThisCreated.parse
#print axioms JsProof.Test262.ThisCreated.consumed
#print axioms JsProof.Test262.ThisCreated.succeeds
#print axioms JsProof.Test262.ThisCreated.check
#print axioms JsProof.Test262.ThisCreated.Effects
#print axioms JsProof.Test262.ThisCreated.succeeds_iff
#print axioms JsProof.Test262.ThisCreated.check_iff
#print axioms JsProof.Test262.ThisCreated.Pass
#print axioms JsProof.Test262.ThisCreated.pass_both
#print axioms JsProof.Test262.ThisCreated.pass_sloppy
#print axioms JsProof.Test262.ThisCreated.pass_strict
#print axioms JsProof.Test262.ThisCreated.replay
#print axioms JsProof.Test262.ThisCreated.Pass.observes
