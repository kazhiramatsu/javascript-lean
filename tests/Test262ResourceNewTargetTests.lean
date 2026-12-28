import Test262Reflexivity
import Test262ResourceNewTarget

set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ResourceNewTarget.Controls

def accepts (host : Bool) (src : String) : Bool :=
  match lexAll src with
  | .ok tokens => (parse tokens).any (verify host)
  | .error _ => false

theorem here : accepts false
    "var stack;function newTarget(){}newTarget.prototype=true;stack=Reflect.construct(DisposableStack,[],newTarget);assert.sameValue(Object.getPrototypeOf(stack),DisposableStack.prototype);newTarget.prototype=Symbol();stack=Reflect.construct(DisposableStack,[],newTarget);assert.sameValue(Object.getPrototypeOf(stack),DisposableStack.prototype);" = true := by kernel_rfl

theorem there : accepts true
    "var other=$262.createRealm().global;var newTarget=new other.Function();var stack;newTarget.prototype=null;stack=Reflect.construct(DisposableStack,[],newTarget);assert.sameValue(Object.getPrototypeOf(stack),other.DisposableStack.prototype);newTarget.prototype=undefined;stack=Reflect.construct(DisposableStack,[],newTarget);assert.sameValue(Object.getPrototypeOf(stack),other.DisposableStack.prototype);" = true := by kernel_rfl

theorem here_async : accepts false
    "var stack;function newTarget(){}newTarget.prototype=true;stack=Reflect.construct(AsyncDisposableStack,[],newTarget);assert.sameValue(Object.getPrototypeOf(stack),AsyncDisposableStack.prototype);newTarget.prototype=Symbol();stack=Reflect.construct(AsyncDisposableStack,[],newTarget);assert.sameValue(Object.getPrototypeOf(stack),AsyncDisposableStack.prototype);" = true := by kernel_rfl

theorem host_needed : accepts false
    "var other=$262.createRealm().global;var newTarget=new other.Function();var stack;newTarget.prototype=null;stack=Reflect.construct(DisposableStack,[],newTarget);assert.sameValue(Object.getPrototypeOf(stack),other.DisposableStack.prototype);newTarget.prototype=undefined;stack=Reflect.construct(DisposableStack,[],newTarget);assert.sameValue(Object.getPrototypeOf(stack),other.DisposableStack.prototype);" = false := by kernel_rfl

theorem unrequested : accepts true
    "var stack;function newTarget(){}newTarget.prototype=true;stack=Reflect.construct(DisposableStack,[],newTarget);assert.sameValue(Object.getPrototypeOf(stack),DisposableStack.prototype);newTarget.prototype=Symbol();stack=Reflect.construct(DisposableStack,[],newTarget);assert.sameValue(Object.getPrototypeOf(stack),DisposableStack.prototype);" = false := by kernel_rfl

theorem wrong_realm : accepts true
    "var other=$262.createRealm().global;var newTarget=new other.Function();var stack;newTarget.prototype=null;stack=Reflect.construct(DisposableStack,[],newTarget);assert.sameValue(Object.getPrototypeOf(stack),DisposableStack.prototype);newTarget.prototype=undefined;stack=Reflect.construct(DisposableStack,[],newTarget);assert.sameValue(Object.getPrototypeOf(stack),other.DisposableStack.prototype);" = false := by kernel_rfl

theorem no_global : accepts false
    "var stack;function newTarget(){}newTarget.prototype=true;stack=Reflect.construct(DisposableStack,[],newTarget);assert.sameValue(Object.getPrototypeOf(stack),other.DisposableStack.prototype);newTarget.prototype=Symbol();stack=Reflect.construct(DisposableStack,[],newTarget);assert.sameValue(Object.getPrototypeOf(stack),DisposableStack.prototype);" = false := by kernel_rfl

theorem get_array : accepts false
    "var stack;stack=Reflect.construct(DisposableStack,[],Object);assert.sameValue(Object.getPrototypeOf(stack),Object.prototype);var newTarget=function(){}.bind(null);Object.defineProperty(newTarget,\"prototype\",{get:function(){return Array.prototype;}});stack=Reflect.construct(DisposableStack,[],newTarget);assert.sameValue(Object.getPrototypeOf(stack),Array.prototype);" = true := by kernel_rfl

theorem object_wrong : accepts false
    "var stack;stack=Reflect.construct(DisposableStack,[],Object);assert.sameValue(Object.getPrototypeOf(stack),Array.prototype);var newTarget=function(){}.bind(null);Object.defineProperty(newTarget,\"prototype\",{get:function(){return Array.prototype;}});stack=Reflect.construct(DisposableStack,[],newTarget);assert.sameValue(Object.getPrototypeOf(stack),Array.prototype);" = false := by kernel_rfl

theorem array_wrong : accepts false
    "var stack;stack=Reflect.construct(DisposableStack,[],Object);assert.sameValue(Object.getPrototypeOf(stack),Object.prototype);var newTarget=function(){}.bind(null);Object.defineProperty(newTarget,\"prototype\",{get:function(){return Array.prototype;}});stack=Reflect.construct(DisposableStack,[],newTarget);assert.sameValue(Object.getPrototypeOf(stack),Object.prototype);" = false := by kernel_rfl

theorem no_return : accepts false
    "var stack;stack=Reflect.construct(DisposableStack,[],Object);assert.sameValue(Object.getPrototypeOf(stack),Object.prototype);var newTarget=function(){}.bind(null);Object.defineProperty(newTarget,\"prototype\",{get:function(){return\nArray.prototype;}});stack=Reflect.construct(DisposableStack,[],newTarget);assert.sameValue(Object.getPrototypeOf(stack),Array.prototype);" = false := by kernel_rfl

theorem throw_once : accepts false
    "var calls=0;var newTarget=function(){}.bind(null);Object.defineProperty(newTarget,\"prototype\",{get:function(){calls+=1;throw new Test262Error();}});assert.throws(Test262Error,function(){Reflect.construct(DisposableStack,[],newTarget);});assert.sameValue(calls,1);" = true := by kernel_rfl

theorem extra_call : accepts false
    "var calls=0;var newTarget=function(){}.bind(null);Object.defineProperty(newTarget,\"prototype\",{get:function(){calls+=1;throw new Test262Error();}});assert.throws(Test262Error,function(){Reflect.construct(DisposableStack,[],newTarget);});assert.sameValue(calls,2);" = false := by kernel_rfl

theorem newline : accepts false
    "var calls=0;var newTarget=function(){}.bind(null);Object.defineProperty(newTarget,\"prototype\",{get:function(){calls+=1;throw\nnew Test262Error();}});assert.throws(Test262Error,function(){Reflect.construct(DisposableStack,[],newTarget);});assert.sameValue(calls,1);" = false := by kernel_rfl

theorem bad_error : accepts false
    "var calls=0;var newTarget=function(){}.bind(null);Object.defineProperty(newTarget,\"prototype\",{get:function(){calls+=1;throw new TypeError();}});assert.throws(Test262Error,function(){Reflect.construct(DisposableStack,[],newTarget);});assert.sameValue(calls,1);" = false := by kernel_rfl

theorem derived_stack : accepts false
    "class MyDisposableStack extends DisposableStack {}var stack1=new MyDisposableStack();var stack2=stack1.move();assert(stack2 instanceof DisposableStack);assert(!(stack2 instanceof MyDisposableStack));" = true := by kernel_rfl

theorem derived_async : accepts false
    "class MyAsyncDisposableStack extends AsyncDisposableStack {}var stack1=new MyAsyncDisposableStack();var stack2=stack1.move();assert(stack2 instanceof AsyncDisposableStack);assert(!(stack2 instanceof MyAsyncDisposableStack));" = true := by kernel_rfl

theorem species : accepts false
    "class MyDisposableStack extends DisposableStack {}var stack1=new MyDisposableStack();var stack2=stack1.move();assert(stack2 instanceof DisposableStack);assert(stack2 instanceof MyDisposableStack);" = false := by kernel_rfl

theorem unparsed : accepts false
    "class MyDisposableStack extends DisposableStack {}var stack1=new MyDisposableStack();var stack2=stack1.move();assert(stack2 instanceof DisposableStack);assert(!(stack2 instanceof MyDisposableStack));another();" = false := by kernel_rfl

end JsProof.Test262.ResourceNewTarget.Controls

#print axioms JsProof.Test262.ResourceNewTarget.pass
#print axioms JsProof.Test262.ResourceNewTarget.proved
#print axioms JsProof.Test262.ResourceNewTarget.verified
#print axioms JsProof.Test262.ResourceNewTarget.effect
#print axioms JsProof.Test262.ResourceNewTarget.instances
#print axioms JsProof.Test262.ResourceNewTarget.delegated
#print axioms JsProof.Test262.ResourceNewTarget.outside
#print axioms JsProof.Test262.ResourceNewTarget.transferred
#print axioms JsProof.Test262.ResourceNewTarget.interrupted
#print axioms JsProof.Test262.ResourceNewTarget.throwing
#print axioms JsProof.Test262.ResourceNewTarget.custom_result
#print axioms JsProof.Test262.ResourceNewTarget.own_access
#print axioms JsProof.Test262.ResourceNewTarget.side_effect
#print axioms JsProof.Test262.ResourceNewTarget.ran
#print axioms JsProof.Test262.ResourceNewTarget.attached
#print axioms JsProof.Test262.ResourceNewTarget.edited
#print axioms JsProof.Test262.ResourceNewTarget.traced
#print axioms JsProof.Test262.ResourceNewTarget.changed
#print axioms JsProof.Test262.ResourceNewTarget.allocated
#print axioms JsProof.Test262.ResourceNewTarget.published
#print axioms JsProof.Test262.ResourceNewTarget.prepared
#print axioms JsProof.Test262.ResourceNewTarget.origin
#print axioms JsProof.Test262.ResourceNewTarget.written
#print axioms JsProof.Test262.ResourceNewTarget.disjoint
#print axioms JsProof.Test262.ResourceNewTarget.Controls.here
#print axioms JsProof.Test262.ResourceNewTarget.Controls.there
#print axioms JsProof.Test262.ResourceNewTarget.Controls.here_async
#print axioms JsProof.Test262.ResourceNewTarget.Controls.host_needed
#print axioms JsProof.Test262.ResourceNewTarget.Controls.unrequested
#print axioms JsProof.Test262.ResourceNewTarget.Controls.wrong_realm
#print axioms JsProof.Test262.ResourceNewTarget.Controls.no_global
#print axioms JsProof.Test262.ResourceNewTarget.Controls.get_array
#print axioms JsProof.Test262.ResourceNewTarget.Controls.object_wrong
#print axioms JsProof.Test262.ResourceNewTarget.Controls.array_wrong
#print axioms JsProof.Test262.ResourceNewTarget.Controls.no_return
#print axioms JsProof.Test262.ResourceNewTarget.Controls.throw_once
#print axioms JsProof.Test262.ResourceNewTarget.Controls.extra_call
#print axioms JsProof.Test262.ResourceNewTarget.Controls.newline
#print axioms JsProof.Test262.ResourceNewTarget.Controls.bad_error
#print axioms JsProof.Test262.ResourceNewTarget.Controls.derived_stack
#print axioms JsProof.Test262.ResourceNewTarget.Controls.derived_async
#print axioms JsProof.Test262.ResourceNewTarget.Controls.species
#print axioms JsProof.Test262.ResourceNewTarget.Controls.unparsed
