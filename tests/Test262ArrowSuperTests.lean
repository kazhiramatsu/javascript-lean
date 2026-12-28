import Test262ArrowSuper
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 42000
set_option maxHeartbeats 6000000

namespace JsProof.Test262.ArrowSuper.Tests

def accepts (src : String) : Bool :=
  match lex src with
  | .ok ts => match parse ts with
    | some p => check p
    | none => false
  | .error _ => false


def start := "var count=0;class A{constructor(){count++;}}class B extends A{constructor(){"
def escape := start ++ "super();this.af=_=>super();}}var b=new B();"
def throws (kind : String) := "assert.throws(" ++ kind ++ ",function(){b.af();});"
def count (n : String) := "assert.sameValue(count," ++ n ++ ",'after');"

theorem preserved :
    accepts (escape ++ throws "ReferenceError" ++ count "2") = true := by kernel_rfl
theorem no_rollback :
    accepts (escape ++ throws "ReferenceError" ++ count "1") = false := by kernel_rfl

theorem expected_error :
    accepts (escape ++ throws "TypeError" ++ count "2") = false := by kernel_rfl
theorem no_callback :
    accepts (escape ++ count "1") = false := by kernel_rfl
theorem incomplete :
    accepts (escape ++ throws "ReferenceError") = false := by kernel_rfl

def lexical := start ++ "(_=>super())();}}var bar=new B();"
theorem first_bind : accepts (lexical ++ "assert.sameValue(count,1);") = true := by kernel_rfl
theorem wrong_count : accepts (lexical ++ "assert.sameValue(count,0);") = false := by kernel_rfl
theorem newline :
    accepts (start ++ "(_\n=>super())();}}var bar=new B();assert.sameValue(count,1);") =
      false := by kernel_rfl

def inside := "var count=0;class A{constructor(){count++;}increment(){count++;}}"
  ++ "class B extends A{constructor(){super();(_=>super.increment())();}}"
  ++ "var bar=new B();"
theorem called_from_constructor :
    accepts (inside ++ "assert.sameValue(count,2);") = true := by kernel_rfl
theorem no_missing_increment :
    accepts (inside ++ "assert.sameValue(count,1);") = false := by kernel_rfl

def viaMethod := "var count=0;class A{increment(){count++;}}"
  ++ "class B extends A{incrementer(){(_=>super.increment())();}}"
  ++ "var bar=new B();"
theorem called_from_method :
    accepts (viaMethod ++ "bar.incrementer();assert.sameValue(count,1);") = true := by kernel_rfl
theorem no_method_call :
    accepts (viaMethod ++ "assert.sameValue(count,1);") = false := by kernel_rfl
theorem wrong_base :
    accepts (viaMethod ++ "bar.increment();assert.sameValue(count,1);") = false := by kernel_rfl
theorem extra :
    accepts (lexical ++ "assert.sameValue(count,1);assert(false);") = false := by kernel_rfl


end JsProof.Test262.ArrowSuper.Tests

#print axioms JsProof.Test262.ArrowSuper.Form
#print axioms JsProof.Test262.ArrowSuper.Form.baseMethod
#print axioms JsProof.Test262.ArrowSuper.Form.childMethod
#print axioms JsProof.Test262.ArrowSuper.arrow
#print axioms JsProof.Test262.ArrowSuper.install
#print axioms JsProof.Test262.ArrowSuper.installed
#print axioms JsProof.Test262.ArrowSuper.optional
#print axioms JsProof.Test262.ArrowSuper.optional_iff
#print axioms JsProof.Test262.ArrowSuper.Classes
#print axioms JsProof.Test262.ArrowSuper.start
#print axioms JsProof.Test262.ArrowSuper.setup
#print axioms JsProof.Test262.ArrowSuper.Built
#print axioms JsProof.Test262.ArrowSuper.setup_iff
#print axioms JsProof.Test262.ArrowSuper.Constructor
#print axioms JsProof.Test262.ArrowSuper.Frame
#print axioms JsProof.Test262.ArrowSuper.Frame.find
#print axioms JsProof.Test262.ArrowSuper.Frame.wrap
#print axioms JsProof.Test262.ArrowSuper.lexical
#print axioms JsProof.Test262.ArrowSuper.Classes.frame
#print axioms JsProof.Test262.ArrowSuper.Constructor.plan
#print axioms JsProof.Test262.ArrowSuper.construct
#print axioms JsProof.Test262.ArrowSuper.construct_iff
#print axioms JsProof.Test262.ArrowSuper.Constructor.ops
#print axioms JsProof.Test262.ArrowSuper.invoke
#print axioms JsProof.Test262.ArrowSuper.Invoked
#print axioms JsProof.Test262.ArrowSuper.invoke_iff
#print axioms JsProof.Test262.ArrowSuper.lexical_invoke
#print axioms JsProof.Test262.ArrowSuper.success
#print axioms JsProof.Test262.ArrowSuper.repeated
#print axioms JsProof.Test262.ArrowSuper.localCount
#print axioms JsProof.Test262.ArrowSuper.binding
#print axioms JsProof.Test262.ArrowSuper.incremented
#print axioms JsProof.Test262.ArrowSuper.count_unchanged
#print axioms JsProof.Test262.ArrowSuper.bound_unchanged
#print axioms JsProof.Test262.ArrowSuper.Increment
#print axioms JsProof.Test262.ArrowSuper.Constructed
#print axioms JsProof.Test262.ArrowSuper.built_effect
#print axioms JsProof.Test262.ArrowSuper.repeated_effect
#print axioms JsProof.Test262.ArrowSuper.enter
#print axioms JsProof.Test262.ArrowSuper.enter_iff
#print axioms JsProof.Test262.ArrowSuper.checkThis
#print axioms JsProof.Test262.ArrowSuper.publish
#print axioms JsProof.Test262.ArrowSuper.Published
#print axioms JsProof.Test262.ArrowSuper.published_iff
#print axioms JsProof.Test262.ArrowSuper.callSaved
#print axioms JsProof.Test262.ArrowSuper.Called
#print axioms JsProof.Test262.ArrowSuper.called_iff
#print axioms JsProof.Test262.ArrowSuper.escaped
#print axioms JsProof.Test262.ArrowSuper.Escaped
#print axioms JsProof.Test262.ArrowSuper.escaped_iff
#print axioms JsProof.Test262.ArrowSuper.lexicalCall
#print axioms JsProof.Test262.ArrowSuper.lexicalCall_iff
#print axioms JsProof.Test262.ArrowSuper.Method.owner
#print axioms JsProof.Test262.ArrowSuper.Method.frames
#print axioms JsProof.Test262.ArrowSuper.Method.seek_owner
#print axioms JsProof.Test262.ArrowSuper.Method.index
#print axioms JsProof.Test262.ArrowSuper.Method.increment
#print axioms JsProof.Test262.ArrowSuper.Method.inherited
#print axioms JsProof.Test262.ArrowSuper.Method.Called
#print axioms JsProof.Test262.ArrowSuper.Method.inherited_iff
#print axioms JsProof.Test262.ArrowSuper.Method.Called.dispatch
#print axioms JsProof.Test262.ArrowSuper.Method.Called.receiver
#print axioms JsProof.Test262.ArrowSuper.Method.inside
#print axioms JsProof.Test262.ArrowSuper.Method.inside_iff
#print axioms JsProof.Test262.ArrowSuper.Method.implicitClass
#print axioms JsProof.Test262.ArrowSuper.Method.viaChild
#print axioms JsProof.Test262.ArrowSuper.Method.viaChild_iff
#print axioms JsProof.Test262.ArrowSuper.after_base
#print axioms JsProof.Test262.ArrowSuper.Escaped.twice
#print axioms JsProof.Test262.ArrowSuper.execute
#print axioms JsProof.Test262.ArrowSuper.Executed
#print axioms JsProof.Test262.ArrowSuper.execute_iff
#print axioms JsProof.Test262.ArrowSuper.run
#print axioms JsProof.Test262.ArrowSuper.Program
#print axioms JsProof.Test262.ArrowSuper.Effects
#print axioms JsProof.Test262.ArrowSuper.check
#print axioms JsProof.Test262.ArrowSuper.check_iff
#print axioms JsProof.Test262.ArrowSuper.lex
#print axioms JsProof.Test262.ArrowSuper.Read.method
#print axioms JsProof.Test262.ArrowSuper.Read.bump
#print axioms JsProof.Test262.ArrowSuper.Read.start
#print axioms JsProof.Test262.ArrowSuper.Read.construct
#print axioms JsProof.Test262.ArrowSuper.Read.inner
#print axioms JsProof.Test262.ArrowSuper.Read.body
#print axioms JsProof.Test262.ArrowSuper.Read.create
#print axioms JsProof.Test262.ArrowSuper.Read.observe
#print axioms JsProof.Test262.ArrowSuper.Read.count
#print axioms JsProof.Test262.ArrowSuper.Read.program
#print axioms JsProof.Test262.ArrowSuper.Read.script
#print axioms JsProof.Test262.ArrowSuper.parse
#print axioms JsProof.Test262.ArrowSuper.parse_iff
#print axioms JsProof.Test262.ArrowSuper.Pass
#print axioms JsProof.Test262.ArrowSuper.pass_both
#print axioms JsProof.Test262.ArrowSuper.replay
#print axioms JsProof.Test262.ArrowSuper.Pass.result
#print axioms JsProof.Test262.ArrowSuper.Tests.preserved
#print axioms JsProof.Test262.ArrowSuper.Tests.no_rollback
#print axioms JsProof.Test262.ArrowSuper.Tests.expected_error
#print axioms JsProof.Test262.ArrowSuper.Tests.no_callback
#print axioms JsProof.Test262.ArrowSuper.Tests.incomplete
#print axioms JsProof.Test262.ArrowSuper.Tests.first_bind
#print axioms JsProof.Test262.ArrowSuper.Tests.wrong_count
#print axioms JsProof.Test262.ArrowSuper.Tests.newline
#print axioms JsProof.Test262.ArrowSuper.Tests.called_from_constructor
#print axioms JsProof.Test262.ArrowSuper.Tests.no_missing_increment
#print axioms JsProof.Test262.ArrowSuper.Tests.called_from_method
#print axioms JsProof.Test262.ArrowSuper.Tests.no_method_call
#print axioms JsProof.Test262.ArrowSuper.Tests.wrong_base
#print axioms JsProof.Test262.ArrowSuper.Tests.extra
