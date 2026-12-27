import Test262Defaults
import Test262Reflexivity

/- The source checks below use only independent synthetic Scripts. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Defaults
open Values
open JsProof.Test262.Runtime (Lexeme)

set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.Defaults.lexAll
#print axioms JsProof.Test262.Defaults.parse
#print axioms JsProof.Test262.Defaults.Program.check
#print axioms JsProof.Test262.Defaults.Program.run
#print axioms JsProof.Test262.Defaults.Pass
#print axioms JsProof.Test262.Defaults.scanned
#print axioms JsProof.Test262.Defaults.arity_until
#print axioms JsProof.Test262.Defaults.arity_plain
#print axioms JsProof.Test262.Defaults.splitBind
#print axioms JsProof.Test262.Defaults.Read.take_source
#print axioms JsProof.Test262.Defaults.parsed
#print axioms JsProof.Test262.Defaults.Read.unique_iff
#print axioms JsProof.Test262.Defaults.Program.distinct
#print axioms JsProof.Test262.Defaults.local_cell
#print axioms JsProof.Test262.Defaults.initial_tdz
#print axioms JsProof.Test262.Defaults.Env.bound
#print axioms JsProof.Test262.Defaults.Env.other
#print axioms JsProof.Test262.Defaults.Env.bind_preserves_tdz
#print axioms JsProof.Test262.Defaults.reference_cause
#print axioms JsProof.Test262.Defaults.bumps_global
#print axioms JsProof.Test262.Defaults.bumps_local
#print axioms JsProof.Test262.Defaults.chosen
#print axioms JsProof.Test262.Defaults.nonundefined
#print axioms JsProof.Test262.Defaults.defaulted
#print axioms JsProof.Test262.Defaults.bound
#print axioms JsProof.Test262.Defaults.omitted
#print axioms JsProof.Test262.Defaults.head_present
#print axioms JsProof.Test262.Defaults.aborts_before_tail
#print axioms JsProof.Test262.Defaults.Initializer.raised
#print axioms JsProof.Test262.Defaults.Chosen.raised
#print axioms JsProof.Test262.Defaults.Bound.failure_at
#print axioms JsProof.Test262.Defaults.self_reference
#print axioms JsProof.Test262.Defaults.later_reference
#print axioms JsProof.Test262.Defaults.same_iff
#print axioms JsProof.Test262.Defaults.held
#print axioms JsProof.Test262.Defaults.ran
#print axioms JsProof.Test262.Defaults.Ran.at_check
#print axioms JsProof.Test262.Defaults.verified
#print axioms JsProof.Test262.Defaults.verified_all
#print axioms JsProof.Test262.Defaults.started
#print axioms JsProof.Test262.Defaults.Started.suspended
#print axioms JsProof.Test262.Defaults.Started.failed
#print axioms JsProof.Test262.Defaults.Started.entered
#print axioms JsProof.Test262.Defaults.evaluated
#print axioms JsProof.Test262.Defaults.delivered
#print axioms JsProof.Test262.Defaults.Delivered.early
#print axioms JsProof.Test262.Defaults.Delivered.no_resume
#print axioms JsProof.Test262.Defaults.completed
#print axioms JsProof.Test262.Defaults.Completes.early
#print axioms JsProof.Test262.Defaults.Completes.paused
#print axioms JsProof.Test262.Defaults.Completes.resumed
#print axioms JsProof.Test262.Defaults.Program.sound
#print axioms JsProof.Test262.Defaults.pass
#print axioms JsProof.Test262.Defaults.Read.present_iff

namespace Tests

def accepted (body : String) : Bool :=
  match lexAll body with
  | .error _ => false
  | .ok ts => (parse ts).any (fun p => p.check)

-- Successful definitions and assertions.
example : accepted "var n=0;function h(a,b=7,c=b,){assert.sameValue(a,1);assert.sameValue(c,7);n=n+1;}h(1,void 0);assert.sameValue(h.length,1);assert.sameValue(n,1);" = true := by kernel_rfl
example : accepted "var n=0;var h;h=(a=7)=>{assert.sameValue(a,7);n+=1;};h();assert.sameValue(n,1);" = true := by kernel_rfl
example : accepted "var outer=0;var entered=0;class Q{static *m(x=outer+=1){entered+=1;assert.sameValue(x,1);}}Q.m();var f=Q.m;assert.sameValue(outer,1);assert.sameValue(entered,0);assert.sameValue(f.length,0);" = true := by kernel_rfl
example : accepted "var outer=0;var entered=0;class Q{static *m(x=outer+=1){entered+=1;assert.sameValue(x,1);}}Q.m().next();assert.sameValue(outer,1);assert.sameValue(entered,1);" = true := by kernel_rfl
example : accepted "var count=0;function h(x=count+=1,y=y,z=count+=1){count+=1;}assert.throws(ReferenceError,function(){h();});assert.sameValue(count,1);" = true := by kernel_rfl
example : accepted "var count=0;function h(x=count+=1,y=y,z=count+=1){count+=1;}h(9,3);assert.sameValue(count,2);" = true := by kernel_rfl
example : accepted "var n=0;function* h(a=n+=1,b=(function(){throw new Test262Error();}()),c=n+=1){n+=1;}assert.throws(Test262Error,function(){h();});assert.sameValue(n,1);" = true := by kernel_rfl
example : accepted "var n=0;function* h(a=n+=1,b=(function(){throw new Test262Error();}()),c=n+=1){n+=1;}h(undefined,1);assert.sameValue(n,2);" = true := by kernel_rfl
example : accepted "var n=0;function* h(a=n+=1,b=(function(){throw new Test262Error();}()),c=n+=1){n+=1;}h(undefined,1).next();assert.sameValue(n,3);" = true := by kernel_rfl
example : accepted "var u=4;function h(u=1,v=u+=1,w=u){assert.sameValue(u,2);assert.sameValue(v,2);assert.sameValue(w,2);}h();assert.sameValue(u,4);" = true := by kernel_rfl
example : accepted "var u=4;function h(u=v,v=3){}assert.throws(ReferenceError,function(){h();});assert.sameValue(u,4);" = true := by kernel_rfl
example : accepted "var u=4;function h(v=u,u=3){}assert.throws(ReferenceError,function(){h();});assert.sameValue(u,4);" = true := by kernel_rfl
example : accepted "var u=4;function h(v=u,u=3){assert.sameValue(v,4);assert.sameValue(u,3);}h(u);assert.sameValue(u,4);" = true := by kernel_rfl
example : accepted "var u=4;function h(v=u){assert.sameValue(v,4);}h();assert.sameValue(u,4);" = true := by kernel_rfl
example : accepted "var n=0;class Q{m(x=2,){n+=1;assert.sameValue(x,2);}}Q.prototype.m(void 0,8);var f=Q.prototype.m;assert.sameValue(f.length,0);assert.sameValue(n,1);" = true := by kernel_rfl
example : accepted "var n=0;var Q=class{*m(a,b,){assert.sameValue(b,0);n+=1;}};Q.prototype.m(null,0,NaN).next();var f=Q.prototype.m;assert.sameValue(n,1);assert.sameValue(f.length,2);" = true := by kernel_rfl
example : accepted "var obj={};var g=3;var m=(x=g+=1,y=x)=>{assert.sameValue(x,obj);assert.sameValue(y,obj);};m(obj);assert.sameValue(g,3);" = true := by kernel_rfl
example : accepted "var n=0;function h(a=n+=1,b=n+=1,c=n+=1,d=n+=1,e=n+=1){assert.sameValue(a,false);assert.sameValue(b,'');assert.sameValue(c,null);assert.sameValue(d,0);assert.sameValue(e,NaN);}h(false,'',null,0,NaN);assert.sameValue(n,0);" = true := by kernel_rfl
example : accepted "var x=0;var h=function*(x=x+=1){};assert.throws(ReferenceError,function(){h();});assert.sameValue(x,0);" = true := by kernel_rfl
example : accepted "var x=5;function h(a=x,b=x+=1,c=x){assert.sameValue(a,5);assert.sameValue(c,6);}h();assert.sameValue(x,6);" = true := by kernel_rfl
example : accepted "var x=9007199254740990;function h(y=x+=1){}h();assert.sameValue(x,9007199254740991);" = true := by kernel_rfl

-- A mismatch or abrupt completion prevents success.
example : accepted "var n=0;function h(a,b=7,c=b,){assert.sameValue(a,1);assert.sameValue(c,7);n=n+1;}h(1,void 0);assert.sameValue(h.length,3);assert.sameValue(n,1);" = false := by kernel_rfl
example : accepted "var n=0;function h(a,b=7,c=b,){assert.sameValue(a,1);assert.sameValue(c,7);n=n+1;}h(1,null);assert.sameValue(h.length,1);assert.sameValue(n,1);" = false := by kernel_rfl
example : accepted "var n=0;var h;h=(a=7)=>{assert.sameValue(a,7);n+=1;};h(false);assert.sameValue(n,1);" = false := by kernel_rfl
example : accepted "var outer=0;var entered=0;class Q{static *m(x=outer+=1){entered+=1;assert.sameValue(x,1);}}Q.m();var f=Q.m;assert.sameValue(outer,1);assert.sameValue(entered,1);assert.sameValue(f.length,0);" = false := by kernel_rfl
example : accepted "var outer=0;var entered=0;class Q{static *m(x=outer+=1){entered+=1;assert.sameValue(x,1);}}Q.m().next();assert.sameValue(outer,0);assert.sameValue(entered,1);" = false := by kernel_rfl
example : accepted "var count=0;function h(x=count+=1,y=y,z=count+=1){count+=1;}assert.throws(ReferenceError,function(){h();});assert.sameValue(count,0);" = false := by kernel_rfl
example : accepted "var count=0;function h(x=count+=1,y=y,z=count+=1){count+=1;}assert.throws(Test262Error,function(){h();});assert.sameValue(count,1);" = false := by kernel_rfl
example : accepted "var n=0;function* h(a=n+=1,b=(function(){throw new Test262Error();}()),c=n+=1){n+=1;}assert.throws(ReferenceError,function(){h();});assert.sameValue(n,1);" = false := by kernel_rfl
example : accepted "var n=0;function* h(a=n+=1,b=(function(){throw new Test262Error();}()),c=n+=1){n+=1;}h(undefined,1);assert.sameValue(n,3);" = false := by kernel_rfl
example : accepted "var u=4;function h(u=1,v=u+=1,w=u){assert.sameValue(u,2);assert.sameValue(v,2);assert.sameValue(w,2);}h();assert.sameValue(u,2);" = false := by kernel_rfl
example : accepted "var n=0;function h(a=n+=1,b=n+=1,c=n+=1,d=n+=1,e=n+=1){assert.sameValue(a,false);assert.sameValue(b,'');assert.sameValue(c,null);assert.sameValue(d,0);assert.sameValue(e,NaN);}h(false,'',null,0,NaN);assert.sameValue(n,5);" = false := by kernel_rfl
example : accepted "var first={};var second={};function h(x=first){assert.sameValue(x,second);}h();assert.sameValue(h.length,0);" = false := by kernel_rfl

-- Invalid parameter lists and restricted productions.
example : accepted "var n=0;var h;h=(a=7)\n=>{assert.sameValue(a,7);n+=1;};h();assert.sameValue(n,1);" = false := by kernel_rfl
example : accepted "var n=0;var h;h=(a=7)/*\n*/=>{assert.sameValue(a,7);n+=1;};h();assert.sameValue(n,1);" = false := by kernel_rfl
example : accepted "var n=0;var h;h=(a=7)= >{assert.sameValue(a,7);n+=1;};h();assert.sameValue(n,1);" = false := by kernel_rfl
example : accepted "var n=0;var h;h=(a=7,a)=>{assert.sameValue(a,7);n+=1;};h();assert.sameValue(n,1);" = false := by kernel_rfl
example : accepted "var n=0;var h;h=(a,,b)=>{assert.sameValue(a,7);n+=1;};h();assert.sameValue(n,1);" = false := by kernel_rfl
example : accepted "var n=0;var h;h=(a=)=>{assert.sameValue(a,7);n+=1;};h();assert.sameValue(n,1);" = false := by kernel_rfl
example : accepted "var n=0;function h(a,b=7,a,){assert.sameValue(a,1);assert.sameValue(c,7);n=n+1;}h(1,void 0);assert.sameValue(h.length,1);assert.sameValue(n,1);" = false := by kernel_rfl
example : accepted "var n=0;function h(a,b=7,c=b,,){assert.sameValue(a,1);assert.sameValue(c,7);n=n+1;}h(1,void 0);assert.sameValue(h.length,1);assert.sameValue(n,1);" = false := by kernel_rfl
example : accepted "var n=0;function h(a,b=7,c=b,){assert.sameValue(a,1);assert.sameValue(c,7);n=n+1;}h(1,,2);assert.sameValue(h.length,1);assert.sameValue(n,1);" = false := by kernel_rfl
example : accepted "var n=0;function h(a,b=7,c=b,){assert.sameValue(a,1);assert.sameValue(c,7);n=n+1;}h(1,void 0);assert.sameValue(h.length,1);assert.sameValue(n,1);?" = false := by kernel_rfl
example : accepted "var n=0;function* h(a=n+=1,b=(function(){throw\nnew Test262Error();}()),c=n+=1){n+=1;}assert.throws(Test262Error,function(){h();});assert.sameValue(n,1);" = false := by kernel_rfl
example : accepted "var n=0;function* h(a=n+=1,b=(function(){throw/*\n*/new Test262Error();}()),c=n+=1){n+=1;}assert.throws(Test262Error,function(){h();});assert.sameValue(n,1);" = false := by kernel_rfl
example : accepted "var n=0;function h(a,class=7,c=b,){assert.sameValue(a,1);assert.sameValue(c,7);n=n+1;}h(1,void 0);assert.sameValue(h.length,1);assert.sameValue(n,1);" = false := by kernel_rfl
example : accepted "var outer=0;var entered=0;class Q{static *prototype(x=outer+=1){entered+=1;assert.sameValue(x,1);}}Q.prototype();assert.sameValue(outer,1);" = false := by kernel_rfl

-- Unsupported syntax or values are never used to certify a Script.
example : accepted "var n=0;var h;h=(a=09)=>{assert.sameValue(a,7);n+=1;};h();assert.sameValue(n,1);" = false := by kernel_rfl
example : accepted "var n=0;function h(a,b=7,c=b,){assert.sameValue(a,1);assert.sameValue(c,7);n=n+1;}h(1,void bad());assert.sameValue(h.length,1);assert.sameValue(n,1);" = false := by kernel_rfl
example : accepted "var n=0;function h(a,b=7,...c){assert.sameValue(a,1);assert.sameValue(c,7);n=n+1;}h(1,void 0);assert.sameValue(h.length,1);assert.sameValue(n,1);" = false := by kernel_rfl
example : accepted "var n=0;function h(a,b=7,{c},){assert.sameValue(a,1);assert.sameValue(c,7);n=n+1;}h(1,void 0);assert.sameValue(h.length,1);assert.sameValue(n,1);" = false := by kernel_rfl
example : accepted "var n=0;function h(a,b=7,c=b,){assert.sameValue(a,1);assert.sameValue(c,7);n=n+1;}other(1,void 0);assert.sameValue(h.length,1);assert.sameValue(n,1);" = false := by kernel_rfl
example : accepted "var n=0;function assert(a,b=7,c=b,){assert.sameValue(a,1);assert.sameValue(c,7);n=n+1;}h(1,void 0);assert.sameValue(h.length,1);assert.sameValue(n,1);" = false := by kernel_rfl
example : accepted "var n=0;function h(eval,b=7,c=b,){assert.sameValue(a,1);assert.sameValue(c,7);n=n+1;}h(1,void 0);assert.sameValue(h.length,1);assert.sameValue(n,1);" = false := by kernel_rfl
example : accepted "var n=0;function h(a,b=void 3,c=b,){assert.sameValue(a,1);assert.sameValue(c,7);n=n+1;}h(1,void 0);assert.sameValue(h.length,1);assert.sameValue(n,1);" = false := by kernel_rfl
example : accepted "var n=0;var h;h=(a=7)=>{assert.sameValue(a,7);return;};h();assert.sameValue(n,1);" = false := by kernel_rfl
example : accepted "var n=0;var h;h=(a=1+6)=>{assert.sameValue(a,7);n+=1;};h();assert.sameValue(n,1);" = false := by kernel_rfl
example : accepted "var outer=0;var entered=0;class Q{static *m(x=outer+=1){entered+=1;assert.sameValue(x,1);}}Q.prototype.m();var f=Q.m;assert.sameValue(outer,1);assert.sameValue(entered,0);assert.sameValue(f.length,0);" = false := by kernel_rfl
example : accepted "var outer=0;var entered=0;class Q{static *m(x=outer+=1){entered+=1;assert.sameValue(x,1);}}Q.m();var f=Q.prototype.m;assert.sameValue(outer,1);assert.sameValue(entered,0);assert.sameValue(f.length,0);" = false := by kernel_rfl
example : accepted "var outer=0;var entered=0;class Q{static *m(x=outer+=1){entered+=1;assert.sameValue(x,1);}}Q.m();var f=Q.m;assert.sameValue(outer,1);assert.sameValue(entered,0);assert.sameValue(Q.length,0);" = false := by kernel_rfl
example : accepted "var outer=0;var entered=0;class Q extends R{static *m(x=outer+=1){entered+=1;assert.sameValue(x,1);}}Q.m();var f=Q.m;assert.sameValue(outer,1);assert.sameValue(entered,0);assert.sameValue(f.length,0);" = false := by kernel_rfl
example : accepted "var u=4;var u=9;function h(u=1,v=u+=1,w=u){assert.sameValue(u,2);assert.sameValue(v,2);assert.sameValue(w,2);}h();assert.sameValue(u,4);" = false := by kernel_rfl
example : accepted "var x=9007199254740991;function h(y=x+=1){}h();assert.sameValue(x,9007199254740991);" = false := by kernel_rfl
example : accepted "var u=4;function h(v=notDeclared,u=3){}assert.throws(ReferenceError,function(){h();});assert.sameValue(u,4);" = false := by kernel_rfl
example : accepted "var n=0;function* h(a=n+=1,b=(function(){throw new Test262Error();}()),c=n+=1){n+=1;}assert.throws(Test262Error,function(){throw new Test262Error();});assert.sameValue(n,1);" = false := by kernel_rfl
example : accepted "var n=0;function h(a=3){assert.sameValue(a,4);}assert.throws(Test262Error,function(){h();});assert.sameValue(n,0);" = false := by kernel_rfl
example : accepted "function h(x=`8` / 2){}h();assert.sameValue(h.length,0);" = false := by kernel_rfl
example : accepted "function h(x){}h();" = false := by kernel_rfl
example : accepted "var n=0;function h(a,b=7,c=b,){assert.sameValue(a,1);assert.sameValue(c,7);n=n+1;}h(1,void 0);assert.sameValue(h.length,1);assert.sameValue(n,1);unknown();" = false := by kernel_rfl
example : accepted "var n=0;function h(a,b=7,c=b,){assert.sameValue(a,1);assert.sameValue(c,7);n=n+1;}h(1,void 0).next();assert.sameValue(h.length,1);assert.sameValue(n,1);" = false := by kernel_rfl

end Tests
end JsProof.Test262.Defaults
