import Test262ClassDefault
import Test262Reflexivity

/-!
Synthetic class graphs, grouping and scope controls. No upstream test
source is included.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassDefault
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
set_option Elab.async false
set_option maxHeartbeats 3800000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.ClassDefault.parse
#print axioms JsProof.Test262.ClassDefault.Program.both
#print axioms JsProof.Test262.ClassDefault.field_iff
#print axioms JsProof.Test262.ClassDefault.built_iff
#print axioms JsProof.Test262.ClassDefault.captured
#print axioms JsProof.Test262.ClassDefault.field_written
#print axioms JsProof.Test262.ClassDefault.same_heap
#print axioms JsProof.Test262.ClassDefault.constructed_iff
#print axioms JsProof.Test262.ClassDefault.default_iff
#print axioms JsProof.Test262.ClassDefault.explicit_normal
#print axioms JsProof.Test262.ClassDefault.explicit_iff
#print axioms JsProof.Test262.ClassDefault.delivered_iff
#print axioms JsProof.Test262.ClassDefault.creates_iff
#print axioms JsProof.Test262.ClassDefault.default_forwards
#print axioms JsProof.Test262.ClassDefault.direct_bound
#print axioms JsProof.Test262.ClassDefault.poison_effect
#print axioms JsProof.Test262.ClassDefault.observed_iff
#print axioms JsProof.Test262.ClassDefault.loaded_iff
#print axioms JsProof.Test262.ClassDefault.rejected_iff
#print axioms JsProof.Test262.ClassDefault.makes_iff
#print axioms JsProof.Test262.ClassDefault.step_iff
#print axioms JsProof.Test262.ClassDefault.execute_iff
#print axioms JsProof.Test262.ClassDefault.Trace.focus
#print axioms JsProof.Test262.ClassDefault.Trace.asserted
#print axioms JsProof.Test262.ClassDefault.Trace.skipped
#print axioms JsProof.Test262.ClassDefault.Creates.base_effect
#print axioms JsProof.Test262.ClassDefault.Trace.constructed
#print axioms JsProof.Test262.ClassDefault.run_iff
#print axioms JsProof.Test262.ClassDefault.check_iff
#print axioms JsProof.Test262.ClassDefault.Passed.unique
#print axioms JsProof.Test262.ClassDefault.pass
#print axioms JsProof.Test262.ClassDefault.passBoth

def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).any Program.both
  | _ => false

def fields :=
  "class Base{constructor(x){this.foobar=x;}}class Subclass extends Base{constructor(x){super(x);}}"

def nested (proto value : String) :=
  fields ++ "class Subclass2 extends Subclass{constructor(){super(7,3,1);}}" ++
  "var ss2=new Subclass2(9);assert.sameValue(ss2.foobar," ++ value ++ ");" ++
  "assert.sameValue(Object.getPrototypeOf(ss2)," ++ proto ++ ".prototype);"

def args (expected : String) :=
  "var args,that;class A{constructor(){that=this;args=arguments;}}class B extends A{}" ++
  "new B;assert.sameValue(args.length,0);new B(9,3,8);assert.sameValue(args[1]," ++ expected ++ ");" ++
  "assert.sameValue(that instanceof B,true);var arr=new Array(6);var obj={};" ++
  "assert.throws(TypeError,function(){B.apply(obj,arr);});"

def counted :=
  "var calls=3;class Base{constructor(){calls++;}}class Derived extends Base{}" ++
  "var object=new Derived();assert.sameValue(calls,4);calls=2;" ++
  "assert.throws(TypeError,function(){Derived();});assert.sameValue(calls,2);"

def combined :=
  "class Base{constructor(x){this.foobar=x;}}class Subclass3 extends Base{" ++
  "constructor(x,y){super(x+y);}}var ss3=new Subclass3(1,18-6);assert.sameValue(ss3.foobar,13);" ++
  "assert.sameValue(Object.getPrototypeOf(ss3)===Subclass3.prototype,true);"

def bound :=
  "class A{constructor(x,y){this.x=x;this.y=y;}}class B extends A{};var f=B.bind({},7,8);" ++
  "var s=new f();assert.sameValue(B.prototype,Object.getPrototypeOf(s));" ++
  "assert.sameValue(s.x,7);assert.sameValue(s.y,8);"

def custom :=
  "var obj={};class Base3{constructor(){return obj;}}class Subclass3 extends Base3{};" ++
  "var s3=new Subclass3(1);assert.sameValue(s3,obj,'custom');"

def noIteration :=
  "Array.prototype[Symbol.iterator]=function(){throw new Test262Error('iterator');};" ++
  "class Base{constructor(value){this.value=value;}}class Derived extends Base{}" ++
  "const instance=new Derived(17);assert.sameValue(instance.value,17);"

def descriptor :=
  "var count=1;class C{constructor(){assert.sameValue(Object.getPrototypeOf(this),C.prototype);count++;}}" ++
  "assert.sameValue(C,C.prototype.constructor);" ++
  "var desc=Object.getOwnPropertyDescriptor(C.prototype,'constructor');assert.sameValue(desc.writable,true);" ++
  "var descr=Object.getOwnPropertyDescriptor(C,'prototype');assert.sameValue(descr.enumerable,false);" ++
  "assert.sameValue(descr.writable,false);var c=new C();assert.sameValue(count,2);"

def names :=
  "var C=class C{}\nassert.sameValue(typeof C,'function');" ++
  "class D{}assert.sameValue(Object.getPrototypeOf(D.prototype),Object.prototype);" ++
  "assert.sameValue(Object.getPrototypeOf(C),Function.prototype);" ++
  "var E=class{}\nassert.sameValue(E.name,'E');var F=class{constructor(){}};assert.sameValue(F.name,'F');"

theorem proper_target : accepted (nested "Subclass2" "7") = true := by kernel_rfl
theorem wrong_target : accepted (nested "Subclass" "7") = false := by kernel_rfl
theorem ignored_argument : accepted (nested "Subclass2" "9") = false := by kernel_rfl
theorem parent_args : accepted (args "3") = true := by kernel_rfl
theorem capture_other : accepted (args "8") = false := by kernel_rfl
theorem no_call : accepted counted = true := by kernel_rfl
theorem arithmetic : accepted combined = true := by kernel_rfl
theorem bound_target : accepted bound = true := by kernel_rfl
theorem custom_object : accepted custom = true := by kernel_rfl
theorem direct_list : accepted noIteration = true := by kernel_rfl
theorem descriptor_flags : accepted descriptor = true := by kernel_rfl
theorem named : accepted names = true := by kernel_rfl
theorem duplicate : accepted ("class C{}" ++ names) = false := by kernel_rfl
theorem no_super : accepted ("class A{}class B extends A{constructor(){}}new B();" ++
    "assert.sameValue(typeof B,'function');") = false := by kernel_rfl
theorem restricted : accepted ("var obj={};class C{constructor(){return\nobj;}}var c=new C();" ++
    "assert.sameValue(c,obj);") = false := by kernel_rfl
theorem postfix_asi : accepted ("var calls=1;class A{constructor(){calls/*\n*/++;}}new A();" ++
    "assert.sameValue(calls,2);") = false := by kernel_rfl
theorem bound_length : accepted ("class Base{constructor(x,y){this.x=x;this.y=y;}}" ++
    "var f=Base.bind({},9);assert.sameValue(f.length,0);") = false := by kernel_rfl
theorem long_holes : accepted ("class D{}var obj={};var arr=new Array(128);" ++
    "assert.throws(TypeError,function(){D.apply(obj,arr);});") = true := by kernel_rfl
end JsProof.Test262.ClassDefault
