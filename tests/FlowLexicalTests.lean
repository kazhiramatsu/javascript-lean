import FlowSpecs
import Test262Reflexivity

/-! Kernel reductions for lexical initialization and early calls. -/
set_option maxHeartbeats 12000000
set_option maxRecDepth 28000
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.LexicalTests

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

theorem self_recursive :
    observe "function go(){const sum=n=>n===0n?0n:n+sum(n-1n);return sum(4n)===10n}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem arrow_body :
    observe "function go(){const make=()=>{const self=()=>self;return self};const f=make();return f()===f}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem mutual_recursion :
    observe "function go(){const even=n=>n===0n||odd(n-1n);const odd=n=>n!==0n&&even(n-1n);return even(4n)&&odd(3n)}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem forward :
    observe "function go(){const f=()=>++n;let n=8n;return f()===9n&&n===9n}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem forward_nested :
    observe "function go(){const give=()=>()=>x;const f=give();const x=42n;return f()===42n}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem tdz :
    observe "function go(){let n=n;return n}" =
      .done (.error .referenceError) := by kernel_rfl

theorem tdz_assignment :
    observe "function go(){x=1;const x=3}" =
      .done (.error .referenceError) := by kernel_rfl

theorem tdz_typeof :
    observe "function go(){return typeof x;let x}" =
      .done (.error .referenceError) := by kernel_rfl

theorem tdz_forward :
    observe "function go(){const f=()=>n;return f();let n=3}" =
      .done (.error .referenceError) := by kernel_rfl

theorem tdz_shadow :
    observe "function go(){let x=4;{return x;const x=1}}" =
      .done (.error .referenceError) := by kernel_rfl

theorem tdz_builtin :
    observe "function go(){return Object.is(1,1);const Object={}}" =
      .done (.error .referenceError) := by kernel_rfl

theorem tdz_array :
    observe "function go(){return Array.isArray([]);const Array={}}" =
      .done (.error .referenceError) := by kernel_rfl

theorem tdz_throw_before_arguments :
    observe "function go(){let n=0n;try{Array.isArray(++n);let Array}catch{}return n===0n}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem tdz_throw_after_rhs :
    observe "function go(){let n=0n;try{x=++n;const x=4}catch{}return n===1n}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem tdz_compound :
    observe "function go(){let n=0n;try{x+=++n;let x}catch{}return n===0n}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem tdz_escaped :
    observe "function go(){let f;{f=()=>x;try{f()}catch{}let x=9n}return f()===9n}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem tdz_unreachable :
    observe "function go(){return true;let x=x}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem tdz_initializer_throws :
    observe "function fail(){throw 5n}function go(){let saved;try{saved=()=>n;const n=fail()}catch{}return saved()}" =
      .done (.error .referenceError) := by kernel_rfl

theorem tdz_const_reject :
    observe "function go(){let f=()=>x=1n;const x=0n;return f()}" =
      .done (.error .typeError) := by kernel_rfl

theorem tdz_later_undefined :
    observe "function go(){const f=()=>x;let x;return f()===undefined}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem tdz_loop_initial :
    observe "function go(){let g;for(let i=(g=()=>i);;){i=3n;break}return g()===g}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem tdz_loop_header :
    observe "function go(){for(let i=i;;)break}" =
      .done (.error .referenceError) := by kernel_rfl

end JsProof.Flow.LexicalTests

#print axioms JsProof.Flow.LexicalTests.self_recursive
#print axioms JsProof.Flow.LexicalTests.arrow_body
#print axioms JsProof.Flow.LexicalTests.mutual_recursion
#print axioms JsProof.Flow.LexicalTests.forward
#print axioms JsProof.Flow.LexicalTests.forward_nested
#print axioms JsProof.Flow.LexicalTests.tdz
#print axioms JsProof.Flow.LexicalTests.tdz_assignment
#print axioms JsProof.Flow.LexicalTests.tdz_typeof
#print axioms JsProof.Flow.LexicalTests.tdz_forward
#print axioms JsProof.Flow.LexicalTests.tdz_shadow
#print axioms JsProof.Flow.LexicalTests.tdz_builtin
#print axioms JsProof.Flow.LexicalTests.tdz_array
#print axioms JsProof.Flow.LexicalTests.tdz_throw_before_arguments
#print axioms JsProof.Flow.LexicalTests.tdz_throw_after_rhs
#print axioms JsProof.Flow.LexicalTests.tdz_compound
#print axioms JsProof.Flow.LexicalTests.tdz_escaped
#print axioms JsProof.Flow.LexicalTests.tdz_unreachable
#print axioms JsProof.Flow.LexicalTests.tdz_initializer_throws
#print axioms JsProof.Flow.LexicalTests.tdz_const_reject
#print axioms JsProof.Flow.LexicalTests.tdz_later_undefined
#print axioms JsProof.Flow.LexicalTests.tdz_loop_initial
#print axioms JsProof.Flow.LexicalTests.tdz_loop_header
