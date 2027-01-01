import FlowSpecs
import Test262Reflexivity

/-! Cuts, grouping, key effects, nullish coalescing and lexical references. -/
set_option maxHeartbeats 64000000
set_option maxRecDepth 28000
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.ChainTests

private inductive Observation where
  | parsedError
  | blocked (reason : String)
  | exhausted
  | done (out : Reply)

private def observe (s : String) : Observation :=
  match parse s with
  | .error _ => .parsedError
  | .ok m => match execute m 2000 "go" [] with
    | .done out _ => .done out
    | .blocked reason => .blocked reason
    | .exhausted => .exhausted

theorem null_base :
    observe "function go(){return null?.p === undefined;}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem undefined_base :
    observe "function go(){return undefined?.p === undefined;}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem zero_base :
    observe "function go(){const k=()=>{throw 42;};try{(0)?.[k()];}catch(e){return e===42;}return false;}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem false_base :
    observe "function go(){const k=()=>{throw 42;};try{false?.[k()];}catch(e){return e===42;}return false;}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem empty_text :
    observe "function go(){return ''?.length === 0;}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem text_length :
    observe "function go(){return 'ab'?.length === 2;}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem bracket :
    observe "function go(){return ({ x:4 })?.['x'] === 4;}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem computed_comma :
    observe "function go(){let i=0; return [10,11]?.[i++,i]===11 && i===1;}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem continuous :
    observe "function go(){return null?.a.b[0].c() === undefined;}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem extra_guard :
    observe "function go(){return ({x:null})?.x?.a.b === undefined;}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem missing_middle :
    observe "function go(){return ({x:null})?.x.b;}" =
      .done (.error .typeError) := by kernel_rfl

theorem grouped_base :
    observe "function go(){return (null?.a).b;}" =
      .done (.error .typeError) := by kernel_rfl

theorem grouped_guard :
    observe "function go(){return (null?.a)?.b === undefined;}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem coalesce_after :
    observe "function go(){return (null?.a.b ?? 9) === 9;}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem conditional :
    observe "function go(){return (true?.3:4) === 0.3;}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem conditional_zero :
    observe "function go(){return (false?.3:4) === 4;}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem trivia :
    observe "function go(){return null /* a */ ?. /* b */ name === undefined;}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem key_omitted :
    observe "function go(){let i=0; null?.[i++];return i===0;}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem key_run :
    observe "function go(){let i=0; ({})?.[i++];return i===1;}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem key_after_null :
    observe "function go(){let i=0; try {({x:null})?.x[i++];}catch(e){return i===1;}return false;}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem key_uncoerced :
    observe "function go(){let n=0;let k={toString(){n++;return 'x';}};try {({x:null})?.x[k];}catch(e){return n===0;}return false;}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem nested_suffix :
    observe "function go(){let n=0;const q=null; q?.[n++].m(n++);return n===0;}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem group_effect :
    observe "function go(){let n=0;try{(null?.a)[n++];}catch(e){return n===1;}return false;}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem skipped_throw :
    observe "function go(){const f=()=>{throw 1;};return null?.[f()]===undefined;}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem key_throws :
    observe "function go(){const f=()=>{throw 1;};try {({})?.[f()];}catch(e){return e===1;}return false;}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem shadow_undefined :
    observe "function go(){let undefined={v:2};return undefined?.v === 2;}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem tdz_base :
    observe "function go(){let a=b?.x;let b={x:1};return a;}" =
      .done (.error .referenceError) := by kernel_rfl

theorem tdz_skipped :
    observe "function go(){let a=null?.[b];let b='x';return a===undefined;}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem tdz_key :
    observe "function go(){let a=({})?.[b];let b='x';return a;}" =
      .done (.error .referenceError) := by kernel_rfl

theorem arrow_suffix :
    observe "function go(){return ((o)=>o?.a.b)({a:{b:42}})===42;}" =
      .done (.ok (flag true)) := by kernel_rfl

end JsProof.Flow.ChainTests

#print axioms JsProof.Flow.ChainTests.null_base
#print axioms JsProof.Flow.ChainTests.undefined_base
#print axioms JsProof.Flow.ChainTests.zero_base
#print axioms JsProof.Flow.ChainTests.false_base
#print axioms JsProof.Flow.ChainTests.empty_text
#print axioms JsProof.Flow.ChainTests.text_length
#print axioms JsProof.Flow.ChainTests.bracket
#print axioms JsProof.Flow.ChainTests.computed_comma
#print axioms JsProof.Flow.ChainTests.continuous
#print axioms JsProof.Flow.ChainTests.extra_guard
#print axioms JsProof.Flow.ChainTests.missing_middle
#print axioms JsProof.Flow.ChainTests.grouped_base
#print axioms JsProof.Flow.ChainTests.grouped_guard
#print axioms JsProof.Flow.ChainTests.coalesce_after
#print axioms JsProof.Flow.ChainTests.conditional
#print axioms JsProof.Flow.ChainTests.conditional_zero
#print axioms JsProof.Flow.ChainTests.trivia
#print axioms JsProof.Flow.ChainTests.key_omitted
#print axioms JsProof.Flow.ChainTests.key_run
#print axioms JsProof.Flow.ChainTests.key_after_null
#print axioms JsProof.Flow.ChainTests.key_uncoerced
#print axioms JsProof.Flow.ChainTests.nested_suffix
#print axioms JsProof.Flow.ChainTests.group_effect
#print axioms JsProof.Flow.ChainTests.skipped_throw
#print axioms JsProof.Flow.ChainTests.key_throws
#print axioms JsProof.Flow.ChainTests.shadow_undefined
#print axioms JsProof.Flow.ChainTests.tdz_base
#print axioms JsProof.Flow.ChainTests.tdz_skipped
#print axioms JsProof.Flow.ChainTests.tdz_key
#print axioms JsProof.Flow.ChainTests.arrow_suffix
