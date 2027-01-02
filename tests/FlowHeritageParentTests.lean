import FlowStaging

/-! Changing parent lookup, replacement objects and strict early errors. -/
set_option maxHeartbeats 60000000
set_option maxRecDepth 28000
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.HeritageTests

private abbrev observe := TestStage.observe 1800

theorem home_changed :
    observe "function go(){class A{f(){return 1}}class B extends A{f(){return super.f()}}const b=new B();const r=b.f();Object.setPrototypeOf(B.prototype,{f(){return 4}});return r===1&&b.f()===4}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem parent_first :
    observe "function go(){class A{constructor(){this.x=1}}class C{constructor(){this.x=2}}class B extends A{constructor(){super(Object.setPrototypeOf(B,C))}}const b=new B();return b.x*10+new B().x}" =
      .done (.ok (num 12)) := by kernel_rfl

theorem invalid_args :
    observe "function go(){let n=0;class A extends null{constructor(){super(++n)}}try{new A()}catch{}return n===1}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem parent_null :
    observe "function go(){class A extends null{}new A()}" =
      .done (.error .typeError) := by kernel_rfl

theorem direct_call :
    observe "function go(){class A{} A()}" =
      .done (.error .typeError) := by kernel_rfl

theorem before_read :
    observe "function go(){class A{}class B extends A{constructor(){this.x=1;super()}}new B()}" =
      .done (.error .referenceError) := by kernel_rfl

theorem absent_parent :
    observe "function go(){class A{}class B extends A{constructor(){}}new B()}" =
      .done (.error .referenceError) := by kernel_rfl

theorem throws_args :
    observe "function go(){let n=0;class A{constructor(){n++}}class B extends A{constructor(){super((()=>{throw 5})())}}try{new B()}catch(e){return e===5&&n===0}return false}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem closed_alloc :
    observe "function go(){const a=Object.preventExtensions({});class A{constructor(){return a}}class B extends A{x=4}new B()}" =
      .done (.error .typeError) := by kernel_rfl

theorem extends_arrow :
    observe "function go(){class A extends (()=>0){}}" =
      .done (.error .typeError) := by kernel_rfl

theorem invalid_proto :
    observe "function go(){const A=function(){};A.prototype=4;class B extends A{}}" =
      .done (.error .typeError) := by kernel_rfl

theorem extends_bound :
    observe "function go(){class A{}class B extends A.bind(null){}}" =
      .done (.error .typeError) := by kernel_rfl

theorem top_parent :
    observe "function go(){class B extends Parent{y=this.x*2}const b=new B(4);return b.x===4&&b.y===8&&b.t===B}function Parent(x){this.x=x;this.t=new.target}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem proto_setter :
    observe "function go(){class A{['__proto__']=4}const a=new A();return a.__proto__===4&&Object.getPrototypeOf(a)===A.prototype}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem effectful_key :
    observe "function go(){let n=0;class A{[++n]=n}const a=new A();const b=new A();return n===1&&a[1]===1&&b[1]===1}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem replace_proto :
    observe "function go(){class A{}A.prototype={}}" =
      .done (.error .typeError) := by kernel_rfl

theorem class_callable :
    observe "function go(){class A{}return typeof A==='function'&&typeof A.prototype==='object'}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem parent_null_ok :
    observe "function go(){class A extends null{constructor(){return {x:7}}}return Object.getPrototypeOf(A.prototype)===null&&new A().x===7}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem derived_undefined :
    observe "function go(){class A{}class B extends A{constructor(){super();return undefined}}return new B().constructor===B}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem unseen :
    observe "function go(){class A{}class B extends A{constructor(){super();return 0}}new B()}" =
      .done (.error .typeError) := by kernel_rfl

theorem method_not_constructor :
    observe "function go(){class A{m(){}}new A.prototype.m()}" =
      .done (.error .typeError) := by kernel_rfl

theorem computed_constructor :
    observe "function go(){class A{['constructor'](){return 7}}const a=new A();return a.constructor()===7}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem static_prototype :
    observe "function go(){class A{static ['prototype'](){}}}" =
      .done (.error .typeError) := by kernel_rfl

theorem static_proto_field :
    observe "function go(){class A{static ['prototype']=1}}" =
      .done (.error .typeError) := by kernel_rfl

theorem static_cycle :
    observe "function go(){class A{}class B extends A{}Object.setPrototypeOf(A,B)}" =
      .done (.error .typeError) := by kernel_rfl

theorem null_updated :
    observe "function go(){class A{}class B extends A{}Object.setPrototypeOf(B,null);new B()}" =
      .done (.error .typeError) := by kernel_rfl

theorem invalidated :
    observe "function go(){class A{}class B extends A{}Object.setPrototypeOf(B,{});new B()}" =
      .done (.error .typeError) := by kernel_rfl

theorem method_callbase :
    observe "function go(){class A{static get x(){return this.v}}class B extends A{static v=5}return B.x===5}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem syntax_dup :
    observe "function go(){class A{constructor(){}constructor(){}}}" =
      .parsedError := by kernel_rfl

theorem syntax_static :
    observe "function go(){class A{static prototype(){}}}" =
      .parsedError := by kernel_rfl

theorem syntax_constructor_name :
    observe "function go(){class A{constructor=4}}" =
      .parsedError := by kernel_rfl

theorem syntax_ctor_get :
    observe "function go(){class A{get constructor(){return 4}}}" =
      .parsedError := by kernel_rfl

theorem syntax_parent :
    observe "function go(){class A{constructor(){super()}}}" =
      .parsedError := by kernel_rfl

theorem syntax_method_call :
    observe "function go(){class A extends null{f(){super()}}}" =
      .parsedError := by kernel_rfl

theorem syntax_static_call :
    observe "function go(){class A extends null{static f(){super()}}}" =
      .parsedError := by kernel_rfl

theorem syntax_field_call :
    observe "function go(){class A extends null{x=super()}}" =
      .parsedError := by kernel_rfl

theorem syntax_masked :
    observe "function go(){class A extends null{constructor(){const f=function(){super()}}}}" =
      .parsedError := by kernel_rfl

theorem syntax_multiple :
    observe "function go(){class A{}let A;}" =
      .parsedError := by kernel_rfl

theorem syntax_name :
    observe "function go(){const A=class eval{}}" =
      .parsedError := by kernel_rfl

theorem syntax_no_name :
    observe "function go(){class {}}" =
      .parsedError := by kernel_rfl

end JsProof.Flow.HeritageTests

#print axioms JsProof.Flow.HeritageTests.home_changed
#print axioms JsProof.Flow.HeritageTests.parent_first
#print axioms JsProof.Flow.HeritageTests.invalid_args
#print axioms JsProof.Flow.HeritageTests.parent_null
#print axioms JsProof.Flow.HeritageTests.direct_call
#print axioms JsProof.Flow.HeritageTests.before_read
#print axioms JsProof.Flow.HeritageTests.absent_parent
#print axioms JsProof.Flow.HeritageTests.throws_args
#print axioms JsProof.Flow.HeritageTests.closed_alloc
#print axioms JsProof.Flow.HeritageTests.extends_arrow
#print axioms JsProof.Flow.HeritageTests.invalid_proto
#print axioms JsProof.Flow.HeritageTests.extends_bound
#print axioms JsProof.Flow.HeritageTests.top_parent
#print axioms JsProof.Flow.HeritageTests.proto_setter
#print axioms JsProof.Flow.HeritageTests.effectful_key
#print axioms JsProof.Flow.HeritageTests.replace_proto
#print axioms JsProof.Flow.HeritageTests.class_callable
#print axioms JsProof.Flow.HeritageTests.parent_null_ok
#print axioms JsProof.Flow.HeritageTests.derived_undefined
#print axioms JsProof.Flow.HeritageTests.unseen
#print axioms JsProof.Flow.HeritageTests.method_not_constructor
#print axioms JsProof.Flow.HeritageTests.computed_constructor
#print axioms JsProof.Flow.HeritageTests.static_prototype
#print axioms JsProof.Flow.HeritageTests.static_proto_field
#print axioms JsProof.Flow.HeritageTests.static_cycle
#print axioms JsProof.Flow.HeritageTests.null_updated
#print axioms JsProof.Flow.HeritageTests.invalidated
#print axioms JsProof.Flow.HeritageTests.method_callbase
#print axioms JsProof.Flow.HeritageTests.syntax_dup
#print axioms JsProof.Flow.HeritageTests.syntax_static
#print axioms JsProof.Flow.HeritageTests.syntax_constructor_name
#print axioms JsProof.Flow.HeritageTests.syntax_ctor_get
#print axioms JsProof.Flow.HeritageTests.syntax_parent
#print axioms JsProof.Flow.HeritageTests.syntax_method_call
#print axioms JsProof.Flow.HeritageTests.syntax_static_call
#print axioms JsProof.Flow.HeritageTests.syntax_field_call
#print axioms JsProof.Flow.HeritageTests.syntax_masked
#print axioms JsProof.Flow.HeritageTests.syntax_multiple
#print axioms JsProof.Flow.HeritageTests.syntax_name
#print axioms JsProof.Flow.HeritageTests.syntax_no_name
