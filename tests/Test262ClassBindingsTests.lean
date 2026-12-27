import Test262ClassBindingsFacts
import Test262Reflexivity

/- The source checks below use only independent synthetic Scripts. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassBindings
open Values Objects

set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.ClassBindings.lexAll
#print axioms JsProof.Test262.ClassBindings.parse
#print axioms JsProof.Test262.ClassBindings.Program.valid
#print axioms JsProof.Test262.ClassBindings.Program.check
#print axioms JsProof.Test262.ClassBindings.Program.execute
#print axioms JsProof.Test262.ClassBindings.Program.Success
#print axioms JsProof.Test262.ClassBindings.State.captured
#print axioms JsProof.Test262.ClassBindings.State.get
#print axioms JsProof.Test262.ClassBindings.State.set
#print axioms JsProof.Test262.ClassBindings.Closure.invoke
#print axioms JsProof.Test262.ClassBindings.Definition.prepare
#print axioms JsProof.Test262.ClassBindings.Definition.run
#print axioms JsProof.Test262.ClassBindings.Expr.eval
#print axioms JsProof.Test262.ClassBindings.commands
#print axioms JsProof.Test262.ClassBindings.Trace
#print axioms JsProof.Test262.ClassBindings.elements
#print axioms JsProof.Test262.ClassBindings.Sequence
#print axioms JsProof.Test262.ClassBindings.Path.resolve
#print axioms JsProof.Test262.ClassBindings.Selected
#print axioms JsProof.Test262.ClassBindings.Post.run
#print axioms JsProof.Test262.ClassBindings.Observed
#print axioms JsProof.Test262.ClassBindings.AllObserved
#print axioms JsProof.Test262.ClassBindings.Executed
#print axioms JsProof.Test262.ClassBindings.Evaluated
#print axioms JsProof.Test262.ClassBindings.Pass
#print axioms JsProof.Test262.ClassBindings.parsed
#print axioms JsProof.Test262.ClassBindings.layout
#print axioms JsProof.Test262.ClassBindings.State.here
#print axioms JsProof.Test262.ClassBindings.State.there
#print axioms JsProof.Test262.ClassBindings.bound
#print axioms JsProof.Test262.ClassBindings.class_name
#print axioms JsProof.Test262.ClassBindings.temporal_dead_zone
#print axioms JsProof.Test262.ClassBindings.immutable
#print axioms JsProof.Test262.ClassBindings.independent
#print axioms JsProof.Test262.ClassBindings.early_iff
#print axioms JsProof.Test262.ClassBindings.entered
#print axioms JsProof.Test262.ClassBindings.stamped
#print axioms JsProof.Test262.ClassBindings.Entered.names
#print axioms JsProof.Test262.ClassBindings.prepared
#print axioms JsProof.Test262.ClassBindings.data_read
#print axioms JsProof.Test262.ClassBindings.name_read
#print axioms JsProof.Test262.ClassBindings.inherited_own
#print axioms JsProof.Test262.ClassBindings.hidden_read
#print axioms JsProof.Test262.ClassBindings.local_read
#print axioms JsProof.Test262.ClassBindings.block_scope
#print axioms JsProof.Test262.ClassBindings.hidden_actual
#print axioms JsProof.Test262.ClassBindings.command_assign
#print axioms JsProof.Test262.ClassBindings.commands_iff
#print axioms JsProof.Test262.ClassBindings.thrown_suffix
#print axioms JsProof.Test262.ClassBindings.initialized
#print axioms JsProof.Test262.ClassBindings.sequence
#print axioms JsProof.Test262.ClassBindings.stop_all
#print axioms JsProof.Test262.ClassBindings.completed
#print axioms JsProof.Test262.ClassBindings.caught_identity
#print axioms JsProof.Test262.ClassBindings.selected
#print axioms JsProof.Test262.ClassBindings.typeError_origin
#print axioms JsProof.Test262.ClassBindings.invoked_error
#print axioms JsProof.Test262.ClassBindings.term_read
#print axioms JsProof.Test262.ClassBindings.identical
#print axioms JsProof.Test262.ClassBindings.observed
#print axioms JsProof.Test262.ClassBindings.all_observed
#print axioms JsProof.Test262.ClassBindings.executed
#print axioms JsProof.Test262.ClassBindings.evaluated
#print axioms JsProof.Test262.ClassBindings.success
#print axioms JsProof.Test262.ClassBindings.pass
#print axioms JsProof.Test262.ClassBindings.Stable.refl
#print axioms JsProof.Test262.ClassBindings.Stable.trans
#print axioms JsProof.Test262.ClassBindings.Stable.bound
#print axioms JsProof.Test262.ClassBindings.Stable.written
#print axioms JsProof.Test262.ClassBindings.Trace.stable
#print axioms JsProof.Test262.ClassBindings.Initialized.stable
#print axioms JsProof.Test262.ClassBindings.Sequence.stable
#print axioms JsProof.Test262.ClassBindings.Completed.stable
#print axioms JsProof.Test262.ClassBindings.Stable.invoked
#print axioms JsProof.Test262.ClassBindings.Observed.stable
#print axioms JsProof.Test262.ClassBindings.AllObserved.stable
#print axioms JsProof.Test262.ClassBindings.Executed.final
#print axioms JsProof.Test262.ClassBindings.Executed.retained
#print axioms JsProof.Test262.ClassBindings.method_scope
#print axioms JsProof.Test262.ClassBindings.Executed.prototype
#print axioms JsProof.Test262.ClassBindings.Executed.method_call
#print axioms JsProof.Test262.ClassBindings.Executed.method_reads
#print axioms JsProof.Test262.ClassBindings.Executed.method_immutable
#print axioms JsProof.Test262.ClassBindings.AllObserved.checked
#print axioms JsProof.Test262.ClassBindings.Pass.cases

namespace Tests

def accepted (body : String) : Bool :=
  match lexAll body with
  | .error _ => false
  | .ok ts => (parse ts).any Program.check

-- Successful definitions and assertions.
example : accepted "var peek=function(){return Blue;};var put=function(){Blue=null;};var inner,change;var Blue='old';var keep=class Blue extends (inner=function(){return Blue;},change=function(){Blue=null;}){which(){return Blue;}replace(){Blue=null;}};assert.sameValue(peek(),'old');put();assert.sameValue(peek(),null);assert.sameValue(keep.prototype.which(),keep);assert.throws(TypeError,keep.prototype.replace);assert.sameValue(keep.prototype.which(),keep);assert.sameValue(inner(),keep);assert.throws(TypeError,change);assert.sameValue(typeof inner(),'function');" = true := by kernel_rfl
example : accepted "var peek=function(){return Blue;};var put=function(){Blue=null;};class Blue{which(){return Blue;}replace(){Blue=null;}};var keep=peek();assert.sameValue(peek(),keep);put();assert.sameValue(peek(),null);assert.sameValue(keep.prototype.which(),keep);assert.throws(TypeError,keep.prototype.replace);assert.sameValue(keep.prototype.which(),keep);" = true := by kernel_rfl
example : accepted "var peek=function(){return Blue;};var put=function(){Blue=null;};var inner,change;class Blue extends (inner=function(){return Blue;},change=function(){Blue=null;}){which(){return Blue;}replace(){Blue=null;}};var keep=peek();assert.sameValue(peek(),keep);put();assert.sameValue(peek(),null);assert.sameValue(keep.prototype.which(),keep);assert.throws(TypeError,keep.prototype.replace);assert.sameValue(keep.prototype.which(),keep);assert.sameValue(inner(),keep);assert.throws(TypeError,change);assert.sameValue(typeof inner(),'function');" = true := by kernel_rfl
example : accepted "var peek=function(){return Blue;};var put=function(){Blue=null;};var Blue='old';var keep=class Blue{which(){return Blue;}replace(){Blue=null;}};assert.sameValue(peek(),'old');put();assert.sameValue(peek(),null);assert.sameValue(keep.prototype.which(),keep);assert.throws(TypeError,keep.prototype.replace);assert.sameValue(keep.prototype.which(),keep);" = true := by kernel_rfl
example : accepted "assert.throws(ReferenceError,function(){class Hidden extends Hidden{}});" = true := by kernel_rfl
example : accepted "assert.throws(ReferenceError,function(){(class Hidden extends Hidden{});});" = true := by kernel_rfl
example : accepted "assert.throws(ReferenceError,function(){var Hidden=(class Hidden extends Hidden{});});" = true := by kernel_rfl
example : accepted "var item=1;var one,two;class Holder{static{let item=2;one=item;}static{var item=3;two=item;}}assert.sameValue(item,1);assert.sameValue(one,2);assert.sameValue(two,3);" = true := by kernel_rfl
example : accepted "let item=1;var one,two;class Holder{static{var item=2;one=item;}static{two=item;}}assert.sameValue(item,1);assert.sameValue(one,2);assert.sameValue(two,1);" = true := by kernel_rfl
example : accepted "var title;class Z{static field=(title=this.name);};assert.sameValue(title,\"Z\");" = true := by kernel_rfl
example : accepted "var title;var Other=class Q{static field=(title=this.name);}\nassert.sameValue(title,\"Q\");" = true := by kernel_rfl
example : accepted "var title;var Foo=class{static field=(title=this.name);};assert.sameValue(title,\"Foo\");" = true := by kernel_rfl
example : accepted "var hold;class Source{static #hidden=true;static{hold=Source.#hidden;}}assert.sameValue(hold,true);" = true := by kernel_rfl
example : accepted "function Base(){}Base.shade='red';var seen;class Derived extends Base{static{seen=super.shade;}}assert.sameValue(seen,'red');" = true := by kernel_rfl
example : accepted "var cause=new Test262Error();var seen;var effect=false;try{class Sample{static{throw cause;effect=null;}static attr=effect=null;static{effect=null;}}}catch(ex){seen=ex;}assert.sameValue(seen,cause);assert.sameValue(effect,false);" = true := by kernel_rfl
example : accepted "var cause=new Test262Error();var seen;var effect=false;try{class Sample{static{effect=true;throw cause;effect=null;}static attr=effect=null;static{effect=null;}}}catch(ex){seen=ex;}assert.sameValue(seen,cause);assert.sameValue(effect,true);" = true := by kernel_rfl
example : accepted "var hit;class Frame{static{hit=this;}}assert.sameValue(hit,Frame);" = true := by kernel_rfl
example : accepted "let out;class Frame{static{out=new.target;}}assert.sameValue(out,undefined);" = true := by kernel_rfl
example : accepted "class Empty{static{}}" = true := by kernel_rfl
example : accepted "class Hold{static{let item=4;}}assert.sameValue(typeof Hold,'function');" = true := by kernel_rfl

-- A mismatch or abrupt completion prevents success.
example : accepted "var peek=function(){return Blue;};var put=function(){Blue=null;};var inner,change;var Blue='old';var keep=class Blue extends (inner=function(){return Blue;},change=function(){Blue=null;}){which(){return Blue;}replace(){Blue=null;}};assert.sameValue(peek(),'old');put();assert.sameValue(peek(),null);assert.sameValue(keep.prototype.which(),null);assert.throws(TypeError,keep.prototype.replace);assert.sameValue(keep.prototype.which(),keep);assert.sameValue(inner(),keep);assert.throws(TypeError,change);assert.sameValue(typeof inner(),'function');" = false := by kernel_rfl
example : accepted "var peek=function(){return Blue;};var put=function(){Blue=null;};var inner,change;class Blue extends (inner=function(){return Blue;},change=function(){Blue=null;}){which(){return Blue;}replace(){Blue=null;}};var keep=peek();assert.sameValue(peek(),keep);put();assert.sameValue(peek(),null);assert.sameValue(keep.prototype.which(),null);assert.throws(TypeError,keep.prototype.replace);assert.sameValue(keep.prototype.which(),keep);assert.sameValue(inner(),keep);assert.throws(TypeError,change);assert.sameValue(typeof inner(),'function');" = false := by kernel_rfl
example : accepted "var item=1;var one,two;class Holder{static{let item=2;one=item;}static{var item=3;two=item;}}assert.sameValue(item,1);assert.sameValue(one,2);assert.sameValue(two,null);" = false := by kernel_rfl
example : accepted "var title;var Z=class{static field=(title=this.name);};assert.sameValue(title,\"X\");" = false := by kernel_rfl
example : accepted "var hold;class Source{static #hidden=true;static{hold=Source.#hidden;}}assert.sameValue(hold,false);" = false := by kernel_rfl
example : accepted "function Base(){}Base.shade='red';var seen;class Derived extends Base{static{seen=super.shade;}}assert.sameValue(seen,1);" = false := by kernel_rfl
example : accepted "var cause=new Test262Error();var seen;var effect=false;try{class Sample{static{throw cause;effect=null;}static attr=effect=null;static{effect=null;}}}catch(ex){seen=ex;}assert.sameValue(seen,cause);assert.sameValue(effect,true);" = false := by kernel_rfl
example : accepted "var peek=function(){return Blue;};var put=function(){Blue=null;};var inner,change;var Blue='old';var keep=class Blue extends (inner=function(){return Blue;},change=function(){Blue=null;}){which(){return Blue;}replace(){Blue=null;}};assert.sameValue(peek(),'old');put();assert.sameValue(peek(),null);assert.sameValue(keep.prototype.which(),keep);assert.throws(ReferenceError,keep.prototype.replace);assert.sameValue(keep.prototype.which(),keep);assert.sameValue(inner(),keep);assert.throws(TypeError,change);assert.sameValue(typeof inner(),'function');" = false := by kernel_rfl
example : accepted "var x=0;class C{static{let x=1;}}assert.sameValue(x,1);" = false := by kernel_rfl
example : accepted "class K{which(){return\nK;}}assert.sameValue(K.prototype.which(),K);" = false := by kernel_rfl
example : accepted "var F=class{static {}};assert.sameValue(typeof F,'object');" = false := by kernel_rfl
example : accepted "var hit;class Demo{static{hit=new.target;}}assert.sameValue(hit,Demo);" = false := by kernel_rfl

-- Line restrictions, malformed fields and duplicate declarations.
example : accepted "var title;var Foo=class{static field=(title=this.name);}assert.sameValue(title,\"Foo\");" = false := by kernel_rfl
example : accepted "var cause=new Test262Error();var seen;var effect=false;try{class Sample{static{throw\ncause;effect=null;}static attr=effect=null;static{effect=null;}}}catch(ex){seen=ex;}assert.sameValue(seen,cause);assert.sameValue(effect,false);" = false := by kernel_rfl
example : accepted "var hold;class Source{static #hidden=true;static{hold=Source.#missing;}}assert.sameValue(hold,true);" = false := by kernel_rfl
example : accepted "var hold;class Source{static # hidden=true;static{hold=Source.#hidden;}}assert.sameValue(hold,true);" = false := by kernel_rfl
example : accepted "var hold;class Source{static #hidden=0;static #hidden=true;static{hold=Source.#hidden;}}assert.sameValue(hold,true);" = false := by kernel_rfl
example : accepted "var K;class K{ static {} }" = false := by kernel_rfl
example : accepted "class C{static prototype=1;}assert.sameValue(C,C);" = false := by kernel_rfl
example : accepted "class C{static {throw 1;hidden=C.#lost;}}assert.sameValue(C,C);" = false := by kernel_rfl
example : accepted "class C{static {let x;var x;}}assert.sameValue(C,C);" = false := by kernel_rfl

-- Unsupported syntax or values are never used to certify a Script.
example : accepted "var peek=function(){return Blue;};var put=function(){Blue=null;};var inner,change;var Blue='old';var keep=class Blue extends (inner=function(){return Blue;},change=function(){Blue=null;}){which(){return Blue;}replace(){Blue=null;}};assert.sameValue(peek(),'old');put();assert.sameValue(peek(),null);assert.sameValue(keep.prototype.which(),keep);assert.throws(TypeError,keep.prototype.replace);assert.sameValue(keep.prototype.which(),keep);assert.sameValue(inner(),keep);assert.throws(TypeError,change);assert.sameValue(typeof inner(),'function');unknown();" = false := by kernel_rfl
example : accepted "var peek=function(){return Blue;};var put=function(){Blue=null;};var inner,change;var Blue='old';var keep=class Blue extends (inner=function(){return Blue;},change=function(){Blue=null;}){constructor(){return Blue;}replace(){Blue=null;}};assert.sameValue(peek(),'old');put();assert.sameValue(peek(),null);assert.sameValue(keep.prototype.constructor(),keep);assert.throws(TypeError,keep.prototype.replace);assert.sameValue(keep.prototype.constructor(),keep);assert.sameValue(inner(),keep);assert.throws(TypeError,change);assert.sameValue(typeof inner(),'function');" = false := by kernel_rfl
example : accepted "var eval=function(){return Blue;};var put=function(){Blue=null;};var inner,change;var Blue='old';var keep=class Blue extends (inner=function(){return Blue;},change=function(){Blue=null;}){which(){return Blue;}replace(){Blue=null;}};assert.sameValue(peek(),'old');put();assert.sameValue(peek(),null);assert.sameValue(keep.prototype.which(),keep);assert.throws(TypeError,keep.prototype.replace);assert.sameValue(keep.prototype.which(),keep);assert.sameValue(inner(),keep);assert.throws(TypeError,change);assert.sameValue(typeof inner(),'function');" = false := by kernel_rfl
example : accepted "class C{static { eval('var x;'); }}assert.sameValue(C,C);" = false := by kernel_rfl
example : accepted "class C{static { x=1; }}assert.sameValue(C,C);" = false := by kernel_rfl
example : accepted "var a=new Test262Error();var b=new Test262Error();class C{}assert.sameValue(a,b);" = false := by kernel_rfl
example : accepted "var a;class C{static {a=1;}static {throw a;}}assert.sameValue(a,1);" = false := by kernel_rfl
example : accepted "class C{static field=1;}" = false := by kernel_rfl
example : accepted "assert.throws(ReferenceError,function(){class Hidden extends unbound{}});" = false := by kernel_rfl
example : accepted "assert.throws(TypeError,function(){class Hidden extends Hidden{}});" = false := by kernel_rfl
example : accepted "var hold;class Source{static{hold=Source.#hidden;}static #hidden=true;}assert.sameValue(hold,true);" = false := by kernel_rfl
example : accepted "var cause=new Test262Error();var seen;var effect=false;try{class Sample{static{throw cause;unknown();}static attr=effect=null;static{effect=null;}}}catch(ex){seen=ex;}assert.sameValue(seen,cause);assert.sameValue(effect,false);" = false := by kernel_rfl
example : accepted "function Base(){}Base.shade='red';var seen;class Derived extends Base{static{seen=super.different;}}assert.sameValue(seen,'red');" = false := by kernel_rfl
example : accepted "var copy;class Box { static {copy=Box;} }assert.sameValue(copy,Box);1;" = false := by kernel_rfl

-- The name matched by extends is live inside the class from the
-- start, but uninitialized before heritage evaluation.
example : EarlyRead.result ⟨.assigned "Alias","Stem","Stem"⟩ =
    some .referenceError := by kernel_rfl
example : EarlyRead.result ⟨.assigned "Alias","Stem","Alias"⟩ =
    some (.value (.scalar .undef)) := by kernel_rfl
example : EarlyRead.result ⟨.assigned "Alias","Stem","Absent"⟩ = none := by kernel_rfl

example : Form.display (.assigned "Z" none) = "Z" := rfl
example : Form.display (.assigned "Z" (some "Q")) = "Q" := rfl
example : Form.inner (.assigned "Z" none) = none := rfl

end Tests
end JsProof.Test262.ClassBindings
