import Test262ClassEvalFacts
import Test262Reflexivity

/- Independent synthetic sources only. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Classes.FieldEval
open Values Objects

set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.Classes.FieldEval.lexAll
#print axioms JsProof.Test262.Classes.FieldEval.parse
#print axioms JsProof.Test262.Classes.FieldEval.Parsed
#print axioms JsProof.Test262.Classes.FieldEval.Read.subscript
#print axioms JsProof.Test262.Classes.FieldEval.Read.inner
#print axioms JsProof.Test262.Classes.FieldEval.Read.innerTokens
#print axioms JsProof.Test262.Classes.FieldEval.Program.run
#print axioms JsProof.Test262.Classes.FieldEval.Program.check
#print axioms JsProof.Test262.Classes.FieldEval.Program.success
#print axioms JsProof.Test262.Classes.FieldEval.perform
#print axioms JsProof.Test262.Classes.FieldEval.checkSyntax
#print axioms JsProof.Test262.Classes.FieldEval.result
#print axioms JsProof.Test262.Classes.FieldEval.Contains
#print axioms JsProof.Test262.Classes.FieldEval.Violation
#print axioms JsProof.Test262.Classes.FieldEval.Reply.rejected
#print axioms JsProof.Test262.Classes.FieldEval.construct
#print axioms JsProof.Test262.Classes.FieldEval.publicCall
#print axioms JsProof.Test262.Classes.FieldEval.later
#print axioms JsProof.Test262.Classes.FieldEval.inspect
#print axioms JsProof.Test262.Classes.FieldEval.Pass
#print axioms JsProof.Test262.Classes.FieldEval.Goal.accepts
#print axioms JsProof.Test262.Classes.FieldEval.splitBind
#print axioms JsProof.Test262.Classes.FieldEval.Read.decoded
#print axioms JsProof.Test262.Classes.FieldEval.Read.complete
#print axioms JsProof.Test262.Classes.FieldEval.parsed
#print axioms JsProof.Test262.Classes.FieldEval.Parsed.payload
#print axioms JsProof.Test262.Classes.FieldEval.Scope.lexical_this
#print axioms JsProof.Test262.Classes.FieldEval.direct
#print axioms JsProof.Test262.Classes.FieldEval.indirect
#print axioms JsProof.Test262.Classes.FieldEval.contains_iff
#print axioms JsProof.Test262.Classes.FieldEval.syntax_iff
#print axioms JsProof.Test262.Classes.FieldEval.clean_iff
#print axioms JsProof.Test262.Classes.FieldEval.direct_violations
#print axioms JsProof.Test262.Classes.FieldEval.indirect_violations
#print axioms JsProof.Test262.Classes.FieldEval.super_never
#print axioms JsProof.Test262.Classes.FieldEval.Reply.rejection
#print axioms JsProof.Test262.Classes.FieldEval.Reply.early
#print axioms JsProof.Test262.Classes.FieldEval.missing_parent_key
#print axioms JsProof.Test262.Classes.FieldEval.perform_normal
#print axioms JsProof.Test262.Classes.FieldEval.perform_error
#print axioms JsProof.Test262.Classes.FieldEval.new_target_direct
#print axioms JsProof.Test262.Classes.FieldEval.super_reference
#print axioms JsProof.Test262.Classes.FieldEval.global_arguments
#print axioms JsProof.Test262.Classes.FieldEval.arrow_call
#print axioms JsProof.Test262.Classes.FieldEval.field_first
#print axioms JsProof.Test262.Classes.FieldEval.delayed
#print axioms JsProof.Test262.Classes.FieldEval.before_access
#print axioms JsProof.Test262.Classes.FieldEval.absent_method
#print axioms JsProof.Test262.Classes.FieldEval.hidden_read
#print axioms JsProof.Test262.Classes.FieldEval.agrees_iff
#print axioms JsProof.Test262.Classes.FieldEval.satisfied
#print axioms JsProof.Test262.Classes.FieldEval.Program.sound
#print axioms JsProof.Test262.Classes.FieldEval.Program.success.syntax
#print axioms JsProof.Test262.Classes.FieldEval.pass
#print axioms JsProof.Test262.Classes.FieldEval.rejected_later
#print axioms JsProof.Test262.Classes.FieldEval.rejected_constructor
#print axioms JsProof.Test262.Classes.FieldEval.Trigger.at_site
#print axioms JsProof.Test262.Classes.FieldEval.syntax_exact
#print axioms JsProof.Test262.Classes.FieldEval.deferred_not_triggered

namespace Tests

def accepts (required : Modes) (body : String) : Bool :=
  match lexAll body with
  | .error _ => false
  | .ok ts => (parse ts).any (fun p => p.check required)

-- Immediate and deferred eval in fields, methods and constructors.
example : accepts .both "var ran=false;class B{}class C extends B{probe=eval(\"ran=true;super();\");}assert.throws(SyntaxError,function(){new C();});assert.sameValue(ran,false);" = true := by kernel_rfl
example : accepts .both "var ran=false;class B{}class C extends B{probe=eval(\"ran=true;() => super().probe;\");}assert.throws(SyntaxError,function(){new C().probe();});assert.sameValue(ran,false);" = true := by kernel_rfl
example : accepts .both "var ran=false;class B{}class C extends B{#probe=eval(\"ran=true;() => super()['x'];\");}assert.throws(SyntaxError,function(){new C().probe();});assert.sameValue(ran,false);" = true := by kernel_rfl
example : accepts .both "var ran=false;class B{}class C extends B{probe=(0,eval)(\"ran=true;super.probe;\");}assert.throws(SyntaxError,function(){new C().probe();});assert.sameValue(ran,false);" = true := by kernel_rfl
example : accepts .both "var ran=false;class B{}class C extends B{probe=(0,eval)(\"ran=true;super['x'];\");}assert.throws(SyntaxError,function(){new C();});assert.sameValue(ran,false);" = true := by kernel_rfl
example : accepts .both "var ran=false;class B{}class C extends B{probe=(0,eval)(\"ran=true;new.target;\");}assert.throws(SyntaxError,function(){new C();});assert.sameValue(ran,false);" = true := by kernel_rfl
example : accepts .both "var ran=false;class B{}class C extends B{#probe=(0,eval)(\"ran=true;() => new.target;\");probe(){return this.#probe();}}assert.throws(SyntaxError,function(){new C().probe();});assert.sameValue(ran,false);" = true := by kernel_rfl
example : accepts .both "var ran=false;class B{}class C extends B{probe=eval(\"ran=true;arguments;\");}assert.throws(SyntaxError,function(){new C();});assert.sameValue(ran,false);" = true := by kernel_rfl
example : accepts .both "var ran=false;class B{}class C extends B{#probe=eval(\"ran=true;() => arguments;\");probe(){return this.#probe();}}assert.throws(SyntaxError,function(){new C().probe();});assert.sameValue(ran,false);" = true := by kernel_rfl
example : accepts .both "var ran=false;class B{}class C extends B{probe=() => {let f=eval(\"ran=true;arguments;\");f();};}assert.throws(SyntaxError,function(){new C().probe();});assert.sameValue(ran,false);" = true := by kernel_rfl
example : accepts .both "var ran=false;class B{}class C extends B{#probe=() => eval(\"ran=true;arguments;\");probe(){return this.#probe();}}assert.throws(SyntaxError,function(){new C().probe();});assert.sameValue(ran,false);" = true := by kernel_rfl
example : accepts .both "var ran=false;class B{}class C extends B{#probe=() => {var t=() => eval(\"ran=true;arguments;\");return t();};probe(){return this.#probe();}}assert.throws(SyntaxError,function(){new C().probe();});assert.sameValue(ran,false);" = true := by kernel_rfl
example : accepts .both "var ran=false;class C{#probe=() => {var t=() => {eval(\"ran=true;arguments;\");};t();};constructor(){this.#probe();}}assert.throws(SyntaxError,function(){new C();});assert.sameValue(ran,false);" = true := by kernel_rfl
example : accepts .both "var ran=false;class B{}class C extends B{probe=() => {var t=() => {eval(\"ran=true;arguments;\");};t();};}assert.throws(SyntaxError,function(){new C().probe();});assert.sameValue(ran,false);" = true := by kernel_rfl
example : accepts .both "var ran=false;class C{#probe=() => eval(\"ran=true;arguments;\");constructor(){this.#probe();}}assert.throws(SyntaxError,function(){new C();});assert.sameValue(ran,false);" = true := by kernel_rfl
example : accepts .both "var ran=false;class B{}class C extends B{probe=eval(\"ran=true;new.target;\");}var c=new C();assert.sameValue(ran,true);assert.sameValue(c.probe,undefined);" = true := by kernel_rfl
example : accepts .both "var ran=false;class B{}class C extends B{#probe=eval(\"ran=true;new.target;\");}var c=new C();assert.sameValue(ran,true);assert.sameValue(c.probe,undefined);" = true := by kernel_rfl
example : accepts .both "var ran=false;class B{}class C extends B{#probe=eval(\"ran=true;() => new.target;\");probe(){this.#probe();}}var c=new C();assert.sameValue(ran,true);assert.sameValue(c.probe(),undefined);" = true := by kernel_rfl
example : accepts .both "var ran=false;class B{}class C extends B{probe=() => eval(\"ran=true;new.target;\");}var c=new C();assert.sameValue(ran,false);assert.sameValue(c.probe(),undefined);" = true := by kernel_rfl
example : accepts .both "var ran=false;class B{}class C extends B{probe=eval(\"ran=true;super.x;\");}new C();assert.sameValue(ran,true);" = true := by kernel_rfl
example : accepts .both "var ran=false;class B{}class C extends B{probe=eval(\"ran=true;() => super.x;\");}new C().probe();assert.sameValue(ran,true);" = true := by kernel_rfl
example : accepts .both "var ran=false;class B{}class C extends B{#probe=() => {var t=() => eval(\"ran=true;super['x'];\");return t();};probe(){return this.#probe();}}new C().probe();assert.sameValue(ran,true);" = true := by kernel_rfl
example : accepts .both "var ran=false;class B{}class C extends B{probe=() => eval(\"ran=true;arguments;\");}new C();assert.sameValue(ran,false);" = true := by kernel_rfl
example : accepts .both "var ran=false;class B{}class C extends B{#probe=() => eval(\"ran=true;arguments;\");}new C();assert.sameValue(ran,false);" = true := by kernel_rfl
example : accepts .both "var ran=false;class B{}class C extends B{probe=() => {let f=eval(\"ran=true;() => new.target;\");f();};}new C().probe();assert.sameValue(ran,true);" = true := by kernel_rfl
example : accepts .both "var ran=false;class B{}class C extends B{#probe=() => {var t=() => eval(\"ran=true;new.target;\");return t();};probe(){return this.#probe();}}var c=new C();assert.sameValue(ran,false);assert.sameValue(c.probe(),undefined);" = true := by kernel_rfl
example : accepts .both "var ran=false;class B{}var C=class extends B{#probe=eval(\"ran=true;() => new.target;\");probe(){return this.#probe();}};assert.sameValue(new C().probe(),undefined);" = true := by kernel_rfl
example : accepts .both "var ran=false;class B{}class C extends B{probe=eval(\"ran = true; ()  =>  super.x;\");}new C().probe();assert.sameValue(ran,true);" = true := by kernel_rfl
example : accepts .both "var ran=false;class B{}class C extends B{probe=eval(\"ran = true; ()  =>  arguments;\");}assert.throws(SyntaxError,function(){new C().probe();});assert.sameValue(ran,false);" = true := by kernel_rfl
example : accepts .both "class B{}class C extends B{#probe=(0,eval)(\"() => super();\");}assert.throws(SyntaxError,function(){new C().probe();});" = true := by kernel_rfl

-- A global arguments binding cannot be certified in strict mode.
example : accepts .both "var arguments=37;var ran=false;class B{}class C extends B{probe=(0,eval)(\"ran=true;arguments;\");}assert.sameValue(new C().probe,arguments);" = false := by kernel_rfl
example : accepts .sloppy "var arguments=37;var ran=false;class B{}class C extends B{probe=(0,eval)(\"ran=true;arguments;\");}assert.sameValue(new C().probe,arguments);" = true := by kernel_rfl
example : accepts .both "var arguments=37;var ran=false;class B{}class C extends B{probe=(0,eval)(\"ran=true;() => arguments;\");}assert.sameValue(new C().probe(),arguments);" = false := by kernel_rfl
example : accepts .sloppy "var arguments=37;var ran=false;class B{}class C extends B{probe=(0,eval)(\"ran=true;() => arguments;\");}assert.sameValue(new C().probe(),arguments);" = true := by kernel_rfl
example : accepts .both "var arguments=37;var ran=false;class B{}class C extends B{#probe=(0,eval)(\"ran=true;arguments;\");probe(){return this.#probe;}}assert.sameValue(new C().probe(),arguments);" = false := by kernel_rfl
example : accepts .sloppy "var arguments=37;var ran=false;class B{}class C extends B{#probe=(0,eval)(\"ran=true;arguments;\");probe(){return this.#probe;}}assert.sameValue(new C().probe(),arguments);" = true := by kernel_rfl
example : accepts .both "var arguments=37;var ran=false;class B{}class C extends B{#probe=() => (0,eval)(\"ran=true;arguments;\");probe(){return this.#probe();}}assert.sameValue(new C().probe(),arguments);" = false := by kernel_rfl
example : accepts .sloppy "var arguments=37;var ran=false;class B{}class C extends B{#probe=() => (0,eval)(\"ran=true;arguments;\");probe(){return this.#probe();}}assert.sameValue(new C().probe(),arguments);" = true := by kernel_rfl
example : accepts .both "var arguments=37;var ran=false;class B{}class C extends B{probe=() => {var t=() => (0,eval)(\"ran=true;arguments;\");return t();};}assert.sameValue(new C().probe(),arguments);" = false := by kernel_rfl
example : accepts .sloppy "var arguments=37;var ran=false;class B{}class C extends B{probe=() => {var t=() => (0,eval)(\"ran=true;arguments;\");return t();};}assert.sameValue(new C().probe(),arguments);" = true := by kernel_rfl
example : accepts .both "var arguments='data';var ran=false;class B{}class C extends B{probe=() => {var t=() => (0,eval)(\"ran=true;arguments;\");return t();};}assert.sameValue(new C().probe(),'data');" = false := by kernel_rfl
example : accepts .sloppy "var arguments='data';var ran=false;class B{}class C extends B{probe=() => {var t=() => (0,eval)(\"ran=true;arguments;\");return t();};}assert.sameValue(new C().probe(),'data');" = true := by kernel_rfl
example : accepts .both "var arguments=37;var ran=false;class B{}class C extends B{probe=eval(\"ran=true;arguments;\");}assert.throws(SyntaxError,function(){new C();});assert.sameValue(ran,false);" = false := by kernel_rfl
example : accepts .sloppy "var arguments=37;var ran=false;class B{}class C extends B{probe=eval(\"ran=true;arguments;\");}assert.throws(SyntaxError,function(){new C();});assert.sameValue(ran,false);" = true := by kernel_rfl

-- Reversing an observation or claiming the wrong exception cannot pass.
example : accepts .both "var ran=false;class B{}class C extends B{probe=eval(\"ran=true;super.x;\");}assert.throws(SyntaxError,function(){new C();});assert.sameValue(ran,false);" = false := by kernel_rfl
example : accepts .both "var ran=false;class B{}class C extends B{probe=eval(\"ran=true;() => super['x'];\");}assert.throws(SyntaxError,function(){new C().probe();});assert.sameValue(ran,false);" = false := by kernel_rfl
example : accepts .both "var ran=false;class B{}class C extends B{probe=eval(\"ran=true;new.target;\");}assert.throws(SyntaxError,function(){new C();});assert.sameValue(ran,false);" = false := by kernel_rfl
example : accepts .both "var ran=false;class B{}class C extends B{probe=eval(\"ran=true;() => new.target;\");}assert.throws(SyntaxError,function(){new C().probe();});assert.sameValue(ran,false);" = false := by kernel_rfl
example : accepts .both "var ran=false;class B{}class C extends B{probe=() => eval(\"ran=true;arguments;\");}assert.throws(SyntaxError,function(){new C();});assert.sameValue(ran,false);" = false := by kernel_rfl
example : accepts .both "var ran=false;class B{}class C extends B{probe=() => {var t=() => eval(\"ran=true;arguments;\");return t();};}assert.throws(SyntaxError,function(){new C();});assert.sameValue(ran,false);" = false := by kernel_rfl
example : accepts .both "var ran=false;class B{}class C extends B{#probe=() => {var t=() => eval(\"ran=true;arguments;\");return t();};probe(){return this.#probe();}}assert.throws(SyntaxError,function(){new C();});assert.sameValue(ran,false);" = false := by kernel_rfl
example : accepts .both "var ran=false;class B{}class C extends B{probe=eval(\"ran=true;arguments;\");}assert.throws(SyntaxError,function(){new C().probe();});assert.sameValue(ran,true);" = false := by kernel_rfl
example : accepts .both "var ran=false;class B{}class C extends B{probe=eval(\"ran=true;() => arguments;\");}assert.throws(SyntaxError,function(){new C().probe();});assert.sameValue(ran,true);" = false := by kernel_rfl
example : accepts .both "var ran=false;class B{}class C extends B{#probe=eval(\"ran=true;super();\");}assert.throws(SyntaxError,function(){new C().probe();});assert.sameValue(ran,true);" = false := by kernel_rfl
example : accepts .both "var ran=false;class B{}class C extends B{probe=(0,eval)(\"ran=true;() => new.target;\");}assert.throws(SyntaxError,function(){new C().probe();});assert.sameValue(ran,true);" = false := by kernel_rfl
example : accepts .both "var ran=false;class B{}class C extends B{probe=(0,eval)(\"ran=true;super.x;\");}assert.throws(SyntaxError,function(){new C().probe();});assert.sameValue(ran,true);" = false := by kernel_rfl
example : accepts .both "var ran=false;class B{}class C extends B{probe=() => eval(\"ran=true;new.target;\");}var c=new C();assert.sameValue(ran,true);assert.sameValue(c.probe(),undefined);" = false := by kernel_rfl
example : accepts .both "var ran=false;class B{}class C extends B{probe=eval(\"ran=true;new.target;\");}var c=new C();assert.sameValue(ran,false);assert.sameValue(c.probe,undefined);" = false := by kernel_rfl
example : accepts .both "var ran=false;class B{}class C extends B{probe=eval(\"ran=true;new.target;\");}var c=new C();assert.sameValue(ran,true);assert.sameValue(c.probe,null);" = false := by kernel_rfl
example : accepts .both "var ran=false;class B{}class C extends B{probe=eval(\"ran=true;super.x;\");}new C();assert.sameValue(ran,false);" = false := by kernel_rfl
example : accepts .both "var ran=false;class B{}class C extends B{probe=() => eval(\"ran=true;arguments;\");}new C();assert.sameValue(ran,true);" = false := by kernel_rfl
example : accepts .both "var ran=false;class B{}class C extends B{#probe=eval(\"ran=true;new.target;\");}assert.throws(SyntaxError,function(){new C().probe();});assert.sameValue(ran,false);" = false := by kernel_rfl
example : accepts .both "var ran=false;class B{}class C extends B{probe=eval(\"ran=true;new.target;\");}assert.throws(SyntaxError,function(){new C().probe();});assert.sameValue(ran,false);" = false := by kernel_rfl

-- Outer grammar failures are never interpreted as callback exceptions.
example : accepts .both " class C{probe=eval('arguments;');}class C{}assert.throws(SyntaxError,function(){new C();});" = false := by kernel_rfl
example : accepts .both "var ran=false;class B{}class C extends B{probe=()\n=> eval(\"ran=true;arguments;\");}assert.throws(SyntaxError,function(){new C().probe();});assert.sameValue(ran,false);" = false := by kernel_rfl
example : accepts .both "var ran=false;class B{}class C extends B{probe=() = > eval(\"ran=true;arguments;\");}assert.throws(SyntaxError,function(){new C().probe();});assert.sameValue(ran,false);" = false := by kernel_rfl
example : accepts .both "var ran=false;class B{}class C extends B{#probe=() => {var t=() => eval(\"ran=true;arguments;\");return t();};probe(){return this.#missing();}}assert.throws(SyntaxError,function(){new C().probe();});assert.sameValue(ran,false);" = false := by kernel_rfl
example : accepts .both "var ran=false;class C{#probe=() => eval(\"ran=true;arguments;\");constructor(){super();this.#probe();}}assert.throws(SyntaxError,function(){new C().probe();});assert.sameValue(ran,false);" = false := by kernel_rfl
example : accepts .both "var ran=false;class B{}class C extends B{#constructor=eval(\"ran=true;arguments;\");}assert.throws(SyntaxError,function(){new C().constructor();});assert.sameValue(ran,false);" = false := by kernel_rfl
example : accepts .both "var ran=false;class B{} 'use strict';class eval extends B{probe=eval(\"ran=true;arguments;\");}assert.throws(SyntaxError,function(){new eval().probe();});assert.sameValue(ran,false);" = false := by kernel_rfl

-- An unsupported inner Script or an unrecognized host operation is inconclusive.
example : accepts .both "var ran=false;class B{}class C extends B{probe=eval(\"not supported()\");}assert.throws(SyntaxError,function(){new C().probe();});assert.sameValue(ran,false);" = false := by kernel_rfl
example : accepts .both "var ran=false;class B{}class C extends B{probe=eval(\"run(); arguments;\");}assert.throws(SyntaxError,function(){new C().probe();});assert.sameValue(ran,false);" = false := by kernel_rfl
example : accepts .both "var ran=false;class B{}class C extends B{probe=eval(\"ran=true; arguments; unknown();\");}assert.throws(SyntaxError,function(){new C().probe();});assert.sameValue(ran,false);" = false := by kernel_rfl
example : accepts .both "var ran=false;class B{}class C extends B{probe=eval(\"ran=true; arguments;;\");}assert.throws(SyntaxError,function(){new C().probe();});assert.sameValue(ran,false);" = false := by kernel_rfl
example : accepts .both "var ran=false;class B{}class C extends B{probe=eval(\"ran=true; arguments; // comment\");}assert.throws(SyntaxError,function(){new C().probe();});assert.sameValue(ran,false);" = false := by kernel_rfl
example : accepts .both "var ran=false;class B{}class C extends B{probe=eval(\"ran=true; super.foo();\");}assert.throws(SyntaxError,function(){new C().probe();});assert.sameValue(ran,false);" = false := by kernel_rfl
example : accepts .both "var ran=false;class B{}class C extends B{probe=eval(\"ran=true; super.constructor;\");}assert.throws(SyntaxError,function(){new C().probe();});assert.sameValue(ran,false);" = false := by kernel_rfl
example : accepts .both "var ran=false;class B{}class C extends B{probe=eval(\"ran=true; super['toString'];\");}assert.throws(SyntaxError,function(){new C().probe();});assert.sameValue(ran,false);" = false := by kernel_rfl
example : accepts .both "var ran=false;class B{}class C extends B{probe=eval(\"ran=true; super['__proto__'];\");}assert.throws(SyntaxError,function(){new C().probe();});assert.sameValue(ran,false);" = false := by kernel_rfl
example : accepts .both "var ran=false;class B{}class C extends B{probe=eval(\"ran=true; () : arguments;\");}assert.throws(SyntaxError,function(){new C().probe();});assert.sameValue(ran,false);" = false := by kernel_rfl
example : accepts .both "var ran=false;class B{}class C extends B{probe=eval(\"ran=true; () = > arguments;\");}assert.throws(SyntaxError,function(){new C().probe();});assert.sameValue(ran,false);" = false := by kernel_rfl
example : accepts .both "var ran=false;class B{}class C extends B{probe=eval(\"ran=true; ()\\n=> arguments;\");}assert.throws(SyntaxError,function(){new C().probe();});assert.sameValue(ran,false);" = false := by kernel_rfl
example : accepts .both "var ran=false;class B{}class C extends B{probe=eval(\"ran=true; () => {arguments;}\");}assert.throws(SyntaxError,function(){new C().probe();});assert.sameValue(ran,false);" = false := by kernel_rfl
example : accepts .both "var ran=false;class B{}class C extends B{probe=eval(\"ran=true; () => unknown;\");}assert.throws(SyntaxError,function(){new C().probe();});assert.sameValue(ran,false);" = false := by kernel_rfl
example : accepts .both "var ran=false;class B{}class C extends B{probe=eval(\"ran=true; super!'x'*;\");}assert.throws(SyntaxError,function(){new C().probe();});assert.sameValue(ran,false);" = false := by kernel_rfl
example : accepts .both "var ran=false;class B{}class C extends B{probe=eval(\"ran=true; new.target;arguments;\");}assert.throws(SyntaxError,function(){new C().probe();});assert.sameValue(ran,false);" = false := by kernel_rfl
example : accepts .both "var ran=false;class B{}class C extends B{probe=eval(\"ran=true; \\\\u0061rguments;\");}assert.throws(SyntaxError,function(){new C().probe();});assert.sameValue(ran,false);" = false := by kernel_rfl
example : accepts .both "var ran=false;class B{}class C extends B{probe=eval(\"ran=true; \u2028arguments;\");}assert.throws(SyntaxError,function(){new C().probe();});assert.sameValue(ran,false);" = false := by kernel_rfl
example : accepts .both "var ran=false;class B{}class C extends B{probe=eval(\"ran=true; `arguments`;\");}assert.throws(SyntaxError,function(){new C().probe();});assert.sameValue(ran,false);" = false := by kernel_rfl
example : accepts .both "var ran=false;class B{}class C extends B{probe=eval(\"ran=true; 'arguments';\");}assert.throws(SyntaxError,function(){new C().probe();});assert.sameValue(ran,false);" = false := by kernel_rfl
example : accepts .both "var ran=false;class B{}class C extends B{probe=eval(\"ran=true; /* arguments */ new.target;\");}assert.throws(SyntaxError,function(){new C().probe();});assert.sameValue(ran,false);" = false := by kernel_rfl
example : accepts .both "var ran=false;class B{}class C extends B{probe=eval(\"ran=true; arguments( ;\");}assert.throws(SyntaxError,function(){new C().probe();});assert.sameValue(ran,false);" = false := by kernel_rfl
example : accepts .both "var f=false;class B{}class C extends B{probe=() => {let f=eval(\"f=true;arguments;\");f();};}assert.throws(SyntaxError,function(){new C().probe();});assert.sameValue(f,false);" = false := by kernel_rfl
example : accepts .both "var t=false;class B{}class C extends B{probe=() => {var t=() => eval(\"t=true;arguments;\");return t();};}assert.throws(SyntaxError,function(){new C().probe();});assert.sameValue(t,false);" = false := by kernel_rfl
example : accepts .both "var eval=0;var ran=false;class B{}class C extends B{probe=eval(\"ran=true;arguments;\");}assert.throws(SyntaxError,function(){new C().probe();});assert.sameValue(ran,false);" = false := by kernel_rfl
example : accepts .both "var SyntaxError=0;var ran=false;class B{}class C extends B{probe=eval(\"ran=true;arguments;\");}assert.throws(SyntaxError,function(){new C().probe();});assert.sameValue(ran,false);" = false := by kernel_rfl
example : accepts .both "var ran=false;class B{}class C extends B{probe=eval(\"ran=true;arguments;\");}assert.throws(SyntaxError,function(){new C().probe();});assert.sameValue(ran,false);unexpected();" = false := by kernel_rfl
example : accepts .both "var ran=false;class B{}class C extends B{probe=(1, eval)(\"ran=true;arguments;\");}assert.throws(SyntaxError,function(){new C().probe();});assert.sameValue(ran,false);" = false := by kernel_rfl
example : accepts .both "var ran=false;class B{}class C extends B{probe=obj.eval(\"ran=true;arguments;\");}assert.throws(SyntaxError,function(){new C().probe();});assert.sameValue(ran,false);" = false := by kernel_rfl
example : accepts .both "var ran=false;class B{}class C extends B{probe=wrapper(\"ran=true;arguments;\");}assert.throws(SyntaxError,function(){new C().probe();});assert.sameValue(ran,false);" = false := by kernel_rfl
example : accepts .both "var ran=false;class B{}class C extends B{probe=eval(\"ran=true;arguments;\");}assert.throws(TypeError,function(){new C().probe();});assert.sameValue(ran,false);" = false := by kernel_rfl

end Tests
end JsProof.Test262.Classes.FieldEval
