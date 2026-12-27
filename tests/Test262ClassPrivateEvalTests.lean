import Test262ClassPrivateEvalFacts
import Test262Reflexivity

/- The source checks below use only independent synthetic Scripts. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Classes.PrivateEval
open Values Objects

set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.Classes.PrivateEval.Program.check
#print axioms JsProof.Test262.Classes.PrivateEval.Program.Passed
#print axioms JsProof.Test262.Classes.PrivateEval.parse
#print axioms JsProof.Test262.Classes.PrivateEval.Read.inner
#print axioms JsProof.Test262.Classes.PrivateEval.Host.env
#print axioms JsProof.Test262.Classes.PrivateEval.Activation.eval
#print axioms JsProof.Test262.Classes.PrivateEval.Pass
#print axioms JsProof.Test262.Classes.PrivateEval.splitBind
#print axioms JsProof.Test262.Classes.PrivateEval.Read.complete
#print axioms JsProof.Test262.Classes.PrivateEval.parsed
#print axioms JsProof.Test262.Classes.PrivateEval.Code.resolves
#print axioms JsProof.Test262.Classes.PrivateEval.Code.rejects_iff
#print axioms JsProof.Test262.Classes.PrivateEval.Code.entered
#print axioms JsProof.Test262.Classes.PrivateEval.later_decl
#print axioms JsProof.Test262.Classes.PrivateEval.outside_class
#print axioms JsProof.Test262.Classes.PrivateEval.Early.passed
#print axioms JsProof.Test262.Classes.PrivateEval.Activation.ran
#print axioms JsProof.Test262.Classes.PrivateEval.Activation.failed
#print axioms JsProof.Test262.Classes.PrivateEval.read_back
#print axioms JsProof.Test262.Classes.PrivateEval.checked
#print axioms JsProof.Test262.Classes.PrivateEval.Checked.field
#print axioms JsProof.Test262.Classes.PrivateEval.omitted
#print axioms JsProof.Test262.Classes.PrivateEval.Initializer.passed
#print axioms JsProof.Test262.Classes.PrivateEval.supplied
#print axioms JsProof.Test262.Classes.PrivateEval.Method.prepared
#print axioms JsProof.Test262.Classes.PrivateEval.Method.selected
#print axioms JsProof.Test262.Classes.PrivateEval.Method.passed_positive
#print axioms JsProof.Test262.Classes.PrivateEval.missing
#print axioms JsProof.Test262.Classes.PrivateEval.Method.failed
#print axioms JsProof.Test262.Classes.PrivateEval.Method.passed
#print axioms JsProof.Test262.Classes.PrivateEval.Method.Passed.misspelled
#print axioms JsProof.Test262.Classes.PrivateEval.Program.sound
#print axioms JsProof.Test262.Classes.PrivateEval.pass
#print axioms JsProof.Test262.Classes.PrivateEval.declares_self
#print axioms JsProof.Test262.Classes.PrivateEval.in_class
#print axioms JsProof.Test262.Classes.PrivateEval.Early.Passed.before_write
#print axioms JsProof.Test262.Classes.PrivateEval.Early.Passed.not_declared
#print axioms JsProof.Test262.Classes.PrivateEval.Method.Passed.brand
#print axioms JsProof.Test262.Classes.PrivateEval.Method.Passed.cause
#print axioms JsProof.Test262.Classes.PrivateEval.Initializer.Passed.after_setter

namespace Tests

def accepted (body : String) : Bool :=
  match lexAll body with
  | .error _ => false
  | .ok ts => (parse ts).any (fun p => p.check)

-- Successful definitions and assertions.
example : accepted "class Q{#n=7;q(){return eval(\"this.#n\");}}class R{#n=7;}let a=new Q();assert.sameValue(a.q(),7);let b=new R();assert.throws(TypeError,function(){a.q.call(b);});" = true := by kernel_rfl
example : accepted "class Q{set #n(v){this.side=v;} out=(eval(\"this.#n = 7\"),this.side);}let a=new Q();assert.sameValue(a.out,7);" = true := by kernel_rfl
example : accepted "class Q{set #n(v){this.side=v;}q(u){eval(\"this.#n = u\");}}class R{set #n(v){this.side=v;}}let a=new Q();a.q(7);assert.sameValue(a.side,7);let b=new R();assert.throws(TypeError,function(){a.q.call(b);});" = true := by kernel_rfl
example : accepted "class Q{static #n(){return 7;}static q(){return eval(\"this.#n()\");}}class R{static #n(){return 7;}}assert.sameValue(Q.q(),7);assert.throws(TypeError,function(){Q.q.call(R);});" = true := by kernel_rfl
example : accepted "class Q{static get #n(){return 7;}static q(){return eval(\"this.#n\");}}class R{static get #n(){return 7;}}assert.sameValue(Q.q(),7);assert.throws(TypeError,function(){Q.q.call(R);});" = true := by kernel_rfl
example : accepted "class Q{static set #n(v){this.side=v;}static q(u){eval(\"this.#n = u\");}}class R{static set #n(v){this.side=v;}}Q.q(7);assert.sameValue(Q.side,7);assert.throws(TypeError,function(){Q.other.call(R);});" = true := by kernel_rfl
example : accepted "class Q{get #n(){return 7;} out=eval(\"this.#n\");}let a=new Q();assert.sameValue(a.out,7);" = true := by kernel_rfl
example : accepted "var seen=false;class Q{check(){eval(\"seen=true; this.#n;\");}}assert.throws(SyntaxError,function(){new Q().check();});assert.sameValue(seen,false);" = true := by kernel_rfl
example : accepted "var seen=false;class Q{check(){eval(\"seen=true; this.#n;\");class R extends Q { #n; }}}assert.throws(SyntaxError,function(){new Q().check();});assert.sameValue(seen,false);" = true := by kernel_rfl
example : accepted "var seen=false;class Q{#n;}assert.throws(SyntaxError,function(){eval(\"seen=true; new Q().#n;\");});assert.sameValue(seen,false);" = true := by kernel_rfl
example : accepted "var seen=false;class Q{#m;check(){eval(\"seen=true; this.#n;\");}}assert.throws(SyntaxError,function(){new Q().check();});assert.sameValue(seen,false);" = true := by kernel_rfl
example : accepted "var seen=false;function f(){eval(\"seen=true; this.#n;\");}assert.throws(SyntaxError,function(){f();});assert.sameValue(seen,false);" = true := by kernel_rfl
example : accepted "var seen=false;var box={};assert.throws(SyntaxError,function(){eval(\"seen=true; box.#n;\");});assert.sameValue(seen,false);" = true := by kernel_rfl
example : accepted "var seen=false;class Q{constructor(){eval(\"seen=true; this.#n;\");}}assert.throws(SyntaxError,function(){new Q();});assert.sameValue(seen,false);" = true := by kernel_rfl
example : accepted "class Q{#n=7;q(){return eval(\"this.\\u0023n\");}}class R{#n=7;}let a=new Q();assert.sameValue(a.q(),7);let b=new R();assert.throws(TypeError,function(){a.q.call(b);});" = true := by kernel_rfl

-- A mismatch or abrupt completion prevents success.
example : accepted "class Q{#n=7;q(){return eval(\"this.#n\");}}class R{#n=7;}let a=new Q();assert.sameValue(a.q(),'mismatch');let b=new R();assert.throws(TypeError,function(){a.q.call(b);});" = false := by kernel_rfl
example : accepted "class Q{#n=7; out=eval(\"this.#n\");}let a=new Q();assert.sameValue(a.out,'mismatch');" = false := by kernel_rfl
example : accepted "class Q{set #n(v){this.side=v;}q(u){eval(\"this.#n = u\");}}class R{set #n(v){this.side=v;}}let a=new Q();a.q(7);assert.sameValue(a.side,'mismatch');let b=new R();assert.throws(TypeError,function(){a.q.call(b);});" = false := by kernel_rfl
example : accepted "var seen=false;class Q{#n;check(){eval(\"seen=true; this.#n;\");}}assert.throws(SyntaxError,function(){new Q().check();});assert.sameValue(seen,false);" = false := by kernel_rfl
example : accepted "var seen=false;class Q{#n;check(){eval(\"seen=true; this.#n;\");class R extends Q { #n; }}}assert.throws(SyntaxError,function(){new Q().check();});assert.sameValue(seen,false);" = false := by kernel_rfl
example : accepted "var seen=false;class Q{#n;x=eval(\"seen=true; this.#n;\");}assert.throws(SyntaxError,function(){new Q();});assert.sameValue(seen,false);" = false := by kernel_rfl
example : accepted "var seen=false;class Q{#n;constructor(){eval(\"seen=true; this.#n;\");}}assert.throws(SyntaxError,function(){new Q();});assert.sameValue(seen,false);" = false := by kernel_rfl
example : accepted "var seen=false;class Q{check(){eval(\"seen=true; this.#n;\");}}assert.throws(SyntaxError,function(){new Q().check();});assert.sameValue(seen,true);" = false := by kernel_rfl
example : accepted "class Q{#n=7;q(){return eval(\"this.#n\");}}class R{#n=7;}let a=new Q();assert.sameValue(a.q(),7);let b=new R();assert.throws(TypeError,function(){a.q.call(a);});" = false := by kernel_rfl
example : accepted "class Q{#n=7;q(){return eval(\"this.#n\");}}class R{#n=7;}let a=new Q();assert.sameValue(a.q(),7);let b=new R();assert.throws(SyntaxError,function(){a.q.call(b);});" = false := by kernel_rfl
example : accepted "var seen=false;class Q{check(){eval(\"seen=true; this.#n;\");}}assert.throws(TypeError,function(){new Q().check();});assert.sameValue(seen,false);" = false := by kernel_rfl
example : accepted "class Q{#n=7;q(){return eval(\"this.#n\");}}class R{#n=7;}let a=new Q();assert.sameValue(a.q(),7);let b=new Q();assert.throws(TypeError,function(){a.q.call(b);});" = false := by kernel_rfl

-- Invalid class elements, ASI boundaries and bindings.
example : accepted "class Q{#n=7;q(){return eval(\"this.#n\");}}class Q{#n=7;}let a=new Q();assert.sameValue(a.q(),7);let b=new R();assert.throws(TypeError,function(){a.q.call(b);});" = false := by kernel_rfl
example : accepted "class Q{#n=7;#n=7;q(){return eval(\"this.#n\");}}class R{#n=7;}let a=new Q();assert.sameValue(a.q(),7);let b=new R();assert.throws(TypeError,function(){a.q.call(b);});" = false := by kernel_rfl
example : accepted "class Q{#n=7;q(){return eval(\"this.#n\");}}class R{#n=7;}let a=new Q();assert.sameValue(a.q(),7);let a=new R();assert.throws(TypeError,function(){a.q.call(b);});" = false := by kernel_rfl
example : accepted "class Q{#n=7;constructor({return eval(\"this.#n\");}}class R{#n=7;}let a=new Q();assert.sameValue(a.q(),7);let b=new R();assert.throws(TypeError,function(){a.q.call(b);});" = false := by kernel_rfl
example : accepted "class Q{set #n(v){this.side=v;}q(u,u){eval(\"this.#n = u\");}}class R{set #n(v){this.side=v;}}let a=new Q();a.q(7);assert.sameValue(a.side,7);let b=new R();assert.throws(TypeError,function(){a.q.call(b);});" = false := by kernel_rfl
example : accepted "var if=false;class Q{check(){eval(\"seen=true; this.#n;\");}}assert.throws(SyntaxError,function(){new Q().check();});assert.sameValue(seen,false);" = false := by kernel_rfl
example : accepted "var seen=false;class Q{check(){eval(\"seen=true; this.#n;\");}}assert.throws(SyntaxError,function(){new Q().check();});assert.sameValue(seen,false);class BAD { ast( }" = false := by kernel_rfl

-- Unsupported syntax or values are never used to certify a Script.
example : accepted "class Q{#n=7;q(){return\neval(\"this.#n\");}}class R{#n=7;}let a=new Q();assert.sameValue(a.q(),7);let b=new R();assert.throws(TypeError,function(){a.q.call(b);});" = false := by kernel_rfl
example : accepted "class Q{#n=7;q(){return (0,eval)(\"this.#n\");}}class R{#n=7;}let a=new Q();assert.sameValue(a.q(),7);let b=new R();assert.throws(TypeError,function(){a.q.call(b);});" = false := by kernel_rfl
example : accepted "class Q{#n=7;q(){return eval(\"this.#n; sideEffect()\");}}class R{#n=7;}let a=new Q();assert.sameValue(a.q(),7);let b=new R();assert.throws(TypeError,function(){a.q.call(b);});" = false := by kernel_rfl
example : accepted "class Q{set #n(v){this.side=v;}q(u){eval(\"this.#n = outside\");}}class R{set #n(v){this.side=v;}}let a=new Q();a.q(7);assert.sameValue(a.side,7);let b=new R();assert.throws(TypeError,function(){a.q.call(b);});" = false := by kernel_rfl
example : accepted "class Q{#n=7;q(){return eval(\"this.#n;throw Error();\");}}class R{#n=7;}let a=new Q();assert.sameValue(a.q(),7);let b=new R();assert.throws(TypeError,function(){a.q.call(b);});" = false := by kernel_rfl
example : accepted "class Q{#n=7;q(){return eval(\"this.#n\");}}class R{#n=7;}let a=new Q();assert.sameValue(a.q(),7);let b=new R();assert.throws(TypeError,function(){a.q.apply(b,[]);});" = false := by kernel_rfl
example : accepted "class Q{set #n(v){this.side=v;} out=(eval(\"this.#n = 7\"),this.unseen);}let a=new Q();assert.sameValue(a.out,7);" = false := by kernel_rfl
example : accepted "class Q{ pre=1;#n=7;q(){return eval(\"this.#n\");}}class R{#n=7;}let a=new Q();assert.sameValue(a.q(),7);let b=new R();assert.throws(TypeError,function(){a.q.call(b);});" = false := by kernel_rfl
example : accepted "class Q{#n=7;q(){return eval(\"this.#n\");}}class R{#n=7;}let a=new Q();assert.sameValue(a.q(),7);let b=new R();assert.throws(TypeError,function(){a.q.call(b);}); void 0;" = false := by kernel_rfl
example : accepted "var seen=false;class Q{check(){eval(\" this.#n;\");}}assert.throws(SyntaxError,function(){new Q().check();});assert.sameValue(seen,false);" = false := by kernel_rfl
example : accepted "var seen=false;class Q{check(){eval(\"seen=true; this.#n;while(true){}\");}}assert.throws(SyntaxError,function(){new Q().check();});assert.sameValue(seen,false);" = false := by kernel_rfl
example : accepted "var seen=false;class Q{check(){eval(\"seen=true; this.#n;\");}}assert.throws(SyntaxError,function(){new Q();});assert.sameValue(seen,false);" = false := by kernel_rfl
example : accepted "var seen=false;class Q{check(){eval(\"seen=true; this.#n;\");}}assert.throws(SyntaxError,function(){new Q().other();});assert.sameValue(seen,false);" = false := by kernel_rfl
example : accepted "var seen=false;class Q{check(){Function(\"seen=true; this.#n;\");}}assert.throws(SyntaxError,function(){new Q().check();});assert.sameValue(seen,false);" = false := by kernel_rfl
example : accepted "class Q{#n=7;q(){return eval(\"this.#z\");}}class R{#n=7;}let a=new Q();assert.sameValue(a.q(),7);let b=new R();assert.throws(TypeError,function(){a.q.call(b);});" = false := by kernel_rfl
example : accepted "class Q{set #n(v){this.side=v;}q(u){eval(\"this.#n = arguments[0]\");}}class R{set #n(v){this.side=v;}}let a=new Q();a.q(7);assert.sameValue(a.side,7);let b=new R();assert.throws(TypeError,function(){a.q.call(b);});" = false := by kernel_rfl
example : accepted "class Q{#n=7;q(){return eval(\"this.#n\");}}class R{#n=7;}let a=new Q();assert.sameValue(a.q(),7);let b=new R();assert.throws(TypeError,function(){a.toString.call(b);});" = false := by kernel_rfl

end Tests
end JsProof.Test262.Classes.PrivateEval
