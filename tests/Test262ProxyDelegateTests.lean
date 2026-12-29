import Test262Reflexivity
import Test262ProxyDelegate

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ProxyDelegate.Checks
open Objects Values




open GeneratorMeta (num ascii flag)

def withBound : Program :=
  ⟨.bound 32 1 5 100 6,.null "apply",[num 38,num 39]⟩

def base : Program :=
  ⟨.construct .plain [6] [19],.null "construct",[num 6,num 19]⟩

def boundClass : Program :=
  ⟨.construct (.bound 3) [5] [8],.undefined "construct",[num 8,num 11]⟩

def array : Program := ⟨.construct .array [11,9] [],.absent,[num 11,num 9]⟩

def iterator : Program := ⟨.generator 86 4,.undefined "apply",[num 86,num 4]⟩

example : verify false ⟨.own 8 (ascii "foo") (ascii "missing"),.absent,[flag true,flag false]⟩ =
    true := by kernel_rfl
example : verify false withBound = true := by kernel_rfl
example : verify false {withBound with expected := [num 38,num 107]} = false := by kernel_rfl
example : verify false base = true := by kernel_rfl
example : verify false boundClass = true := by kernel_rfl
example : verify false {boundClass with expected := [num 8,num 8]} = false := by kernel_rfl
example : verify true array = true := by kernel_rfl
example : verify false array = false := by kernel_rfl
example : verify true iterator = true := by kernel_rfl
example : verify true {iterator with expected := [num 4,num 86]} = false := by kernel_rfl

def reads (s : String) : Bool :=
  match lexAll s with
  | .ok t => (parse t).isSome
  | _ => false

def sample (newTarget : String) :=
  "class Foo {constructor(a,b){this.sum=a+b;}} var FooBound=Foo.bind(null,3);" ++
  "var FooTarget=new Proxy(FooBound,{});var FooProxy=new Proxy(FooTarget,{});" ++
  "var foo=new FooBound(5);assert(foo instanceof Foo);assert.sameValue(foo.sum,8);" ++
  "class Bar extends Foo {get isBar(){return true;}}" ++
  "var bar=Reflect.construct(FooProxy,[8]," ++ newTarget ++ ");" ++
  "assert(bar instanceof Bar);assert.sameValue(bar.sum,11);assert(bar.isBar);"
example : reads (sample "Bar") = true := by kernel_rfl
example : reads (sample "Foo") = false := by kernel_rfl
#print axioms JsProof.Test262.ProxyDelegate.passBoth
#print axioms JsProof.Test262.ProxyDelegate.Passed.generated
end JsProof.Test262.ProxyDelegate.Checks
