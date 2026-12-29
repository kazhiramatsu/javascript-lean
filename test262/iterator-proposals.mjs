import assert from "node:assert/strict";
import { Script } from "node:vm";
import { noCoerceCase, traceIteratorProposalCatches } from "./iterator-proposal-catches.mjs";
import { firstExpectation, traceIteratorProposalAssertions } from "./iterator-proposal-assertions.mjs";
import { traceIteratorProposalReceiver } from "./iterator-proposal-receiver.mjs";
import { exponentExpectation, observeIteratorProposalPowers } from "./iterator-proposal-exponent.mjs";
import { orderExpectation } from "./iterator-proposal-order.mjs";
import { skippedExpectation } from "./iterator-proposal-skipped.mjs";
import { stepChecks, stepExpectation } from "./iterator-proposal-steps.mjs";
import { scripts } from "./function-checked.mjs";
import { sha256 } from "./inventory.mjs";
import { scriptContext } from "./realm.mjs";

const property = "propertyHelper.js";
const compare = "compareArray.js";
const groups = new Set(["chunks-evenly-divisible","chunks-last-chunk-partial","chunks-size-1",
  "chunks-size-larger-than-iterator","windows-allow-partial","windows-basic","windows-size-3",
  "windows-size-1","undersized-default","yields-distinct-arrays","iterator-already-exhausted"]);
const digests = new Map([...scripts,
  [compare,"3330423fe116cd96db70077d194471319ae9767ba1c8e2f73d7c133c5204509d"],
  [property,"e2c648048dd2e51b393f1a65391d7348e148ac3646b38f34ae169790f513692e"]
]);
const rangeMismatch="Expected a RangeError but got a TypeError";
const stillOpen="Expected SameValue(«false», «true») to be true";
const absentValidation = new Map([
  ["includes/argument-validation-failure-closes-underlying",rangeMismatch],
  ["includes/skipped-elements-negative-integral-rangeerror",rangeMismatch],
  ["includes/skipped-elements-negative-infinity-rangeerror",rangeMismatch],
  ["includes/skipped-elements-nan-typeerror",stillOpen],
  ["includes/skipped-elements-non-integral-typeerror","closed on -0.1 "+stillOpen],
  ["chunks/argument-validation-failure-closes-underlying","iterator closed when chunkSize is undefined "+stillOpen],
  ["windows/argument-validation-failure-closes-underlying","iterator closed when windowSize is undefined "+stillOpen],
  ["chunks/argument-validation-failure-close-throws",rangeMismatch],
  ["windows/argument-validation-failure-close-throws","return getter is still consulted Expected SameValue(«0», «1») to be true"]
]);
const profileFor = new Map([
  ...["skipped-elements-no-coercion","skipped-elements-not-a-number","skipped-elements-too-large-rangeerror"]
    .map(x=>[x,"iteratorProposalSkipped"]),
  ["chunkSize-out-of-range","iteratorProposalExponent"],
  ["windowSize-out-of-range","iteratorProposalExponent"],
  ["get-next-method-only-once","iteratorProposalForward"],
  ["exhaustion-does-not-call-return","iteratorProposalForward"],
  ["this-plain-iterator","iteratorProposalPlainArray"],
  ["throws-typeerror-when-generator-is-running","iteratorProposalReenter"],
  ["argument-effect-order","iteratorProposalOrder"],
  ["underlying-iterator-not-closed-when-step-throws","iteratorProposalInherited"],
  ...["completed-after-abrupt-completion","get-return-method-throws","iterator-return-method-throws",
      "return-is-forwarded-to-underlying-iterator","return-is-not-forwarded-after-exhaustion"]
    .map(x=>[x,"iteratorProposalClosing"]),
  ["underlying-iterator-advanced-in-parallel","iteratorProposalInterleave"],
  ["underlying-iterator-closed-in-parallel","iteratorProposalInterleave"],
  ["callable","iteratorProposalResult"],["result-is-iterator","iteratorProposalResult"],
  ["result-is-boolean","iteratorProposalResult"],
  ...Array.from(groups,x=>[x,"iteratorProposalGroups"]),
  ...["basic-match-and-miss","object-identity","symbol-identity","samevaluezero-nan",
      "samevaluezero-zeroes","skipped-elements-default","skipped-elements-positive-integral",
      "skipped-elements-zero-and-negative-zero"].map(x=>[x,"iteratorProposalArrays"]),
  ...Array.from(stepChecks,x=>[x,"iteratorProposalSteps"]),
  ["this-non-object","iteratorProposalReceiver"],["this-non-callable-next","iteratorProposalFirst"],
  ["name","iteratorProposalProperties"],["length","iteratorProposalProperties"],
  ["prop-desc","iteratorProposalProperties"],["is-function","iteratorProposalSurface"],
  ["proto","iteratorProposalSurface"],["non-constructible","iteratorProposalConstruct"],
]);
const includesOnly=new Map([
  ["this-plain-iterator","iteratorProposalPlain"],["get-next-method-only-once","iteratorProposalPlain"],
  ["infinite-iterator","iteratorProposalInfinite"],
  ["iterator-has-no-return","iteratorProposalRetained"],
  ...["closes-on-match","exhaustion-does-not-call-return","get-return-method-throws",
    "iterator-return-method-throws","skipped-elements-max-safe-integer","skipped-elements-positive-infinity"]
    .map(x=>[x,"iteratorProposalCounts"]),
]);
export const iteratorProposalProfiles = new Set([...profileFor.values(),...includesOnly.values(),"iteratorProposalValidation","iteratorProposalNoCoerce"]);

export function validateIteratorProposal(row,profile) {
  const {path}=row;
  const found=/^test\/built-ins\/Iterator\/prototype\/(includes|chunks|windows)\/([a-zA-Z0-9-]+)\.js$/.exec(path);
  assert.ok(found,path);
  const [,method,check]=found;
  assert.ok(iteratorProposalProfiles.has(profile),path);
  if (profile==="iteratorProposalArrays" || profile==="iteratorProposalSkipped") assert.equal(method,"includes",path);
  const message=absentValidation.get(method+"/"+check);
  const generator=noCoerceCase(method,check);
  const result = check==="iterator-already-exhausted" && method==="includes";
  assert.equal(generator?"iteratorProposalNoCoerce":message?"iteratorProposalValidation":
    result?"iteratorProposalResult":
      (method==="includes" ? includesOnly.get(check) : undefined) ?? profileFor.get(check),profile,path);
  const includes=profile==="iteratorProposalProperties"?[property]:[];
  const features=method==="includes"?["iterator-includes"]:["iterator-chunking"];
  if (profile==="iteratorProposalPlainArray") includes.push(compare);
  if (profile==="iteratorProposalExponent") {
    assert.ok(exponentExpectation(method,check,true),path);
    features.push("generators");
    if (method==="chunks") features.push("exponentiation");
  }
  if (profile==="iteratorProposalForward") {
    assert.notEqual(method,"includes",path);
    features.push("generators");
    if (method==="windows") features.push("class");
  }
  if (profile==="iteratorProposalReenter") assert.notEqual(method,"includes",path);
  if (profile==="iteratorProposalOrder") includes.push(compare);
  if (generator) features.push("generators");
  if (profile==="iteratorProposalResult") {
    if (method!=="includes") features.push("generators");
    if (check==="result-is-boolean") assert.equal(method,"includes",path);
    if (check==="result-is-iterator") assert.notEqual(method,"includes",path);
  }
  if (profile==="iteratorProposalClosing" || profile==="iteratorProposalInherited") {
    assert.notEqual(method,"includes",path);
    features.push("class");
  }
  if (profile==="iteratorProposalInterleave") {
    assert.notEqual(method,"includes",path);
    features.push("generators");
    if (check==="underlying-iterator-advanced-in-parallel") includes.push(compare);
  }
  if (profile==="iteratorProposalGroups") {
    assert.notEqual(method,"includes",path);
    features.push("generators");
    if (check==="undersized-default") assert.equal(method,"windows",path);
    if (/^(chunks|windows)-/.test(check)) {
      assert.ok(check.startsWith(method+"-"),path);
      includes.push(compare);
    }
  }
  if (method!=="includes" && stepChecks.has(check)) features.push("class");
  if (method!=="includes" && check==="non-constructible") {
    features.push("generators");
    if (method==="chunks") features.push("class");
  }
  assert.deepEqual([row.phase,row.type,row.modes,row.flags,row.features,row.includes,row.harness],
    ["positive",null,["sloppy","strict"],[],features,includes,[...scripts.keys(),...includes]],path);
  return {method,check,message,generator};
}

// A failed new expression by itself cannot separate an unimplemented
// method from a present, non-constructible built-in. Read own attributes
// before propertyHelper has a chance to modify or delete the property.
export function inspectIteratorMember(ctx,method,label) {
  const owner=ctx.Iterator.prototype;
  const d=Object.getOwnPropertyDescriptor(owner,method);
  if (!d) {
    assert.equal(method in owner,false,label);
    return false;
  }
  assert.equal(typeof d.value,"function",label);
  assert.equal(Object.getPrototypeOf(d.value),ctx.Function.prototype,label);
  assert.deepEqual(d,{value:d.value,writable:true,enumerable:false,configurable:true},label);
  for (const [k,value] of [["length",1],["name",method]]) {
    assert.deepEqual(Object.getOwnPropertyDescriptor(d.value,k),
      {value,writable:false,enumerable:false,configurable:true},label);
  }
  assert.throws(()=>Reflect.construct(Object,[],d.value),TypeError,label);
  return true;
}

function traceThrows(ctx,method,label) {
  let calls=0;
  const errors=[];
  ctx.assert.throws=new Proxy(ctx.assert.throws,{
    apply(fn,self,args) {
      assert.equal(self,ctx.assert,label);
      assert.equal(args.length,2,label);
      assert.equal(args[0],ctx.TypeError,label);
      calls++;
      const thunk=new Proxy(args[1],{
        apply(callback,receiver,argv) {
          try { return Reflect.apply(callback,receiver,argv); }
          catch (e) {
            assert.equal(Object.getPrototypeOf(e),ctx.TypeError.prototype,label);
            errors.push(e);
            throw e;
          }
        }
      });
      return Reflect.apply(fn,self,[args[0],thunk]);
    }
  });
  return ()=>{
    assert.equal(calls,3,label);
    assert.equal(new Set(errors).size,3,label);
    const iter=new Script("iter").runInContext(ctx,{timeout:1000});
    assert.equal(ctx.Iterator.prototype.isPrototypeOf(iter),true,label);
    assert.equal(iter[method],ctx.Iterator.prototype[method],label);
    if (method!=="includes") {
      const subclass=new Script("(class extends Iterator {})").runInContext(ctx,{timeout:1000});
      assert.equal(method in subclass,false,label);
    }
  };
}

function observe(row,source,harness,mode,spec) {
  const label=row.path+" ["+mode+"]";
  const {method,check}=spec;
  const text=(mode==="strict"?'"use strict";\n':"")+source;
  const script=new Script(text,{filename:row.path});
  function fresh() {
    const ctx=scriptContext({codeGeneration:{strings:false,wasm:false}});
    for (const file of row.harness) {
      new Script(harness.get(file),{filename:file}).runInContext(ctx,{timeout:1000});
    }
    return ctx;
  }
  const ctx=fresh();
  const present=inspectIteratorMember(ctx,method,label);
  const run=()=>script.runInContext(ctx,{timeout:1000});
  const expected=exponentExpectation(method,check,present)
    ?? firstExpectation(method,check,present) ?? stepExpectation(method,check,present)
    ?? orderExpectation(method,check,present) ?? skippedExpectation(method,check,present);
  if (expected || check==="this-non-object") {
    if (expected && expected.outcome!=="normal") {
      assert.throws(run,e=>{
        assert.equal(Object.getPrototypeOf(e),ctx[expected.outcome].prototype,label);
        if (expected.message!==undefined) assert.equal(e.message,expected.message,label);
        return true;
      },label);
    } else run();
    const observed=fresh();
    assert.equal(inspectIteratorMember(observed,method,label),present,label);
    const input={ctx:observed,script,label,present,method,check};
    observeIteratorProposalPowers(input);
    if (expected) traceIteratorProposalAssertions(input,expected);
    else traceIteratorProposalReceiver(input);
  } else if (spec.generator) {
    run();
    const observed=fresh();
    assert.equal(inspectIteratorMember(observed,method,label),present,label);
    traceIteratorProposalCatches({ctx:observed,script,label,present,method,check});
  } else if (check==="non-constructible") {
    run();
    const observed=fresh();
    assert.equal(inspectIteratorMember(observed,method,label),present,label);
    const finish=traceThrows(observed,method,label);
    script.runInContext(observed,{timeout:1000});
    finish();
  } else if (present) {
    run();
  } else {
    const reason=spec.message ? spec.message : check==="is-function"?'Expected SameValue(«"undefined"», «"function"») to be true':
      check==="prop-desc"?method+" should be an own property":null;
    assert.throws(run,e=>{
      const expected=reason===null?ctx.TypeError:ctx.Test262Error;
      assert.equal(Object.getPrototypeOf(e),expected.prototype,label);
      if (reason!==null) assert.equal(e.message,reason,label);
      return true;
    },label);
  }
}

export function observeIteratorProposals(selection,harness) {
  const seen=new Set();
  let count=0;
  for (const {row,profile,source} of selection) {
    const spec=validateIteratorProposal(row,profile);
    assert.ok(!seen.has(row.path),row.path);
    seen.add(row.path);
    assert.equal(sha256(source),row.sha256,row.path);
    for (const file of row.harness) assert.equal(sha256(harness.get(file)),digests.get(file),file);
    for (const mode of row.modes) {
      observe(row,source,harness,mode,spec);
      count++;
    }
  }
  return count;
}
