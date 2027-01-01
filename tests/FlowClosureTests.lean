import FlowSpecs
import Test262Reflexivity

/-! Kernel reductions for calls through dynamically allocated functions. -/
set_option maxHeartbeats 12000000
set_option maxRecDepth 28000
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.ClosureTests

private inductive Observation where
  | parsedError
  | blocked (reason : String)
  | exhausted
  | done (out : Reply)

private def observe (s : String) : Observation :=
  match parse s with
  | .error _ => .parsedError
  | .ok m => match execute m 96 "go" [] with
    | .done out _ => .done out
    | .blocked reason => .blocked reason
    | .exhausted => .exhausted

theorem escaped :
    observe "function make(n){return ()=>++n} function go(){const a=make(2n);const b=make(2n);return a!==b && a()===3n && a()===4n && b()===3n}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem siblings :
    observe "function pair(n){return {read:()=>n,write:v=>n=v}} function go(){let p=pair(8n);return p.read()===8n && p.write(2n)===2n && p.read()===2n}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem after_capture :
    observe "function go(){let x=1n;const f=()=>x;x=4n;const g=()=>++x;return f()===4n && g()===5n && f()===x}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem lexical_this :
    observe "function give(){return ()=>this} function go(){const a={give};const b={f:a.give()};return b.f()===a && b.f()!==b}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem map_this :
    observe "function go(){return [1n].map(()=>this,{x:2n})[0]===undefined}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem shadow :
    observe "function go(){let x=5n;const f=(x,y,)=>{let z=x+y;return ()=>++z};const g=f(1n,2n);return g()===4n && g()===5n && x===5n}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem nested :
    observe "function go(){const f=x=>y=>z=>x+y+z;return f(1n)(2n)(3n)===6n}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem returned_object :
    observe "function go(){let r=(x=>({x,get:()=>x}))(5n);return r.x===5n && r.get()===5n}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem parameter :
    observe "function go(){const f=(x,y)=>()=>[x,y];return f(5n)()[1]===undefined && f(1n,2n,3n)()[1]===2n}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem argument_effect :
    observe "function go(){let n=1n;const f=x=>n+x;return f(++n)===4n && n===2n}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem before_throw :
    observe "function go(){let n=0n;const f=()=>{++n;throw n};try{f()}catch(e){return e===1n && e===n}return false}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem finally_write :
    observe "function go(){let n=0n;const f=()=>{try{return ++n}finally{++n}};return f()===1n && n===2n}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem catch_capture :
    observe "function go(){let f;try{throw 7n}catch(e){f=()=>++e}return f()===8n && f()===9n}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem inner_block :
    observe "function go(){let f;let x=2n;{let x=4n;f=()=>++x}return f()===5n && x===2n}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem through_method :
    observe "function go(){let n=0n;const inc=()=>++n;let a=[inc];let b=a.map(f=>f());return b[0]===1n && a[0]()===2n && n===2n}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem visit_order :
    observe "function go(){let n=0n;const f=(x,i,a)=>{a[1]=5n;return n+=x};const r=[1n,2n].map(f);return r[0]===1n && r[1]===6n && n===6n}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem per_iteration :
    observe "function go(){const a=[];for(let i=0;i<3;i++){a[i]=()=>i;continue}return a[0]()===0 && a[1]()===1 && a[2]()===2}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem header_alias :
    observe "function go(){let i=0;let a=[];for(;i<2;++i){a[i]=()=>i}return a[0]()===2 && a[1]()===2}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem loop_write :
    observe "function go(){let a=[];for(let i=0;i<2;i++){a[i]=()=>++i}return a[1]()===2 && a[0]()===1 && a[0]()===2}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem accessor :
    observe "function go(){let n=3n;const p={};Object.defineProperty(p,'x',{get:()=>++n,set:v=>n+=v});p.x+=4n;return n===12n && p.x===13n}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem non_writable :
    observe "function go(){const n=0n;const f=()=>n=1n;f()}" =
      .done (.error .typeError) := by kernel_rfl

theorem names :
    observe "function go(){const f=(x,y)=>x;let g;g=()=>1;let a={foo:(()=>1)};return typeof f==='function' && f.length===2 && g.length===0 && f.name==='f' && g.name==='g' && a.foo.name==='foo'}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem assigned_name :
    observe "function go(){let saved; saved??=()=>0;let p={};p.f=()=>1;return saved.name==='saved' && p.f.name===''}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem computed_name :
    observe "function go(){let key='f';return ({[key]:()=>1}).f.name==='f' && ({[3n]:()=>1})[3].name==='3'}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem initializer_write :
    observe "function go(){let x=0n;const f=(x=()=>++x);return x===f && typeof x==='function'}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem reentrant :
    observe "function go(){let n=0n;const add=f=>{const x=++n;return f()+x};return add(()=>++n)===3n && n===2n}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem computed_identity :
    observe "function go(){const f=()=>0;const x={['renamed']:f};return x.renamed===f && f.name==='f'}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem computed_effect :
    observe "function go(){let i=0;const x={[++i]:()=>++i};return x[1].name==='1' && x[1]()===2 && i===2}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem proto_arrow :
    observe "function go(){let box={__proto__:()=>3n};return Object.getPrototypeOf(box)()===3n}" =
      .blocked "prototype is a function" := by kernel_rfl

theorem closure_recursive :
    observe "function go(){let fac;fac=n=>n===0n?1n:n*fac(n-1n);return fac(4n)===24n}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem anonymous_inline :
    observe "function go(){return (true?()=>1:()=>2).name==='' && [()=>3][0].name===''}" =
      .done (.ok (flag true)) := by kernel_rfl

end JsProof.Flow.ClosureTests

#print axioms JsProof.Flow.ClosureTests.escaped
#print axioms JsProof.Flow.ClosureTests.siblings
#print axioms JsProof.Flow.ClosureTests.after_capture
#print axioms JsProof.Flow.ClosureTests.lexical_this
#print axioms JsProof.Flow.ClosureTests.map_this
#print axioms JsProof.Flow.ClosureTests.shadow
#print axioms JsProof.Flow.ClosureTests.nested
#print axioms JsProof.Flow.ClosureTests.returned_object
#print axioms JsProof.Flow.ClosureTests.parameter
#print axioms JsProof.Flow.ClosureTests.argument_effect
#print axioms JsProof.Flow.ClosureTests.before_throw
#print axioms JsProof.Flow.ClosureTests.finally_write
#print axioms JsProof.Flow.ClosureTests.catch_capture
#print axioms JsProof.Flow.ClosureTests.inner_block
#print axioms JsProof.Flow.ClosureTests.through_method
#print axioms JsProof.Flow.ClosureTests.visit_order
#print axioms JsProof.Flow.ClosureTests.per_iteration
#print axioms JsProof.Flow.ClosureTests.header_alias
#print axioms JsProof.Flow.ClosureTests.loop_write
#print axioms JsProof.Flow.ClosureTests.accessor
#print axioms JsProof.Flow.ClosureTests.non_writable
#print axioms JsProof.Flow.ClosureTests.names
#print axioms JsProof.Flow.ClosureTests.assigned_name
#print axioms JsProof.Flow.ClosureTests.computed_name
#print axioms JsProof.Flow.ClosureTests.initializer_write
#print axioms JsProof.Flow.ClosureTests.reentrant
#print axioms JsProof.Flow.ClosureTests.computed_identity
#print axioms JsProof.Flow.ClosureTests.computed_effect
#print axioms JsProof.Flow.ClosureTests.proto_arrow
#print axioms JsProof.Flow.ClosureTests.closure_recursive
#print axioms JsProof.Flow.ClosureTests.anonymous_inline
