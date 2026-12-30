import assert from "node:assert/strict";
import { Script } from "node:vm";
import { pinned, scripts } from "./function-checked.mjs";
import { bindings, makeObserver } from "./try-flow.mjs";

const cases = new Map([
  ["test/harness/fnGlobalObject.js",{"sha256":"603bd84e2d715f3545e4f7ee14a599203ef618ef010b0392268210a851f59b6c","kind":"global","probes":2,"profile":"harnessGlobalThis","dynamic":true}],
  ["test/harness/wellKnownIntrinsicObjects.js",{"sha256":"46717291c15f8fcfc3dbffcb409ab25c3fb699480b6417521db832bd8475faf7","kind":"intrinsic","probes":3,"profile":"harnessGlobalIntrinsic","dynamic":true}],
]);

const helpers = new Map([
  ["harnessGlobalThis",["fnGlobalObject.js","c1cdfdd80333c70a2567377331788555c10fefc50c4cb0c573170baa8864ac1a"]],
  ["harnessGlobalIntrinsic",["wellKnownIntrinsicObjects.js","bf52f7cca33e62937a9f800b67f6c9d4e4a0bc5819115223f6782f8cb84536a4"]]
]);
const controls = new Map([...helpers].map(([profile,include]) => [profile,pinned(
  cases,new Map([[profile,{flags:[],modes:["sloppy","strict"],includes:[include[0]]}]]),
  new Map([...scripts,include])
)]));
export function permitsEval(row,profile) {
  return row.features?.length === 0 && controls.get(profile)?.permitsEval(row,profile) === true;
}
export function verifyEval(row,profile,harness) {
  if (!controls.has(profile)) return false;
  assert.deepEqual(row.features,[],row.path);
  return controls.get(profile).verifyEval(row,profile,harness);
}

const names = [
   "%AggregateError%","%Array%","%ArrayBuffer%","%ArrayIteratorPrototype%",
   "%AsyncFromSyncIteratorPrototype%","%AsyncFunction%","%AsyncGeneratorFunction%","%AsyncGeneratorPrototype%",
   "%AsyncIteratorPrototype%","%Atomics%","%BigInt%","%BigInt64Array%",
   "%BigUint64Array%","%Boolean%","%DataView%","%Date%",
   "%decodeURI%","%decodeURIComponent%","%encodeURI%","%encodeURIComponent%",
   "%Error%","%eval%","%EvalError%","%FinalizationRegistry%",
   "%Float32Array%","%Float64Array%","%ForInIteratorPrototype%","%Function%",
   "%GeneratorFunction%","%GeneratorPrototype%","%Int8Array%","%Int16Array%",
   "%Int32Array%","%isFinite%","%isNaN%","%Iterator%",
   "%IteratorHelperPrototype%","%JSON%","%Map%","%MapIteratorPrototype%",
   "%Math%","%Number%","%Object%","%parseFloat%",
   "%parseInt%","%Promise%","%Proxy%","%RangeError%",
   "%ReferenceError%","%Reflect%","%RegExp%","%RegExpStringIteratorPrototype%",
   "%Set%","%SetIteratorPrototype%","%SharedArrayBuffer%","%String%",
   "%StringIteratorPrototype%","%Symbol%","%SyntaxError%","%ThrowTypeError%",
   "%TypedArray%","%TypeError%","%Uint8Array%","%Uint8ClampedArray%",
   "%Uint16Array%","%Uint32Array%","%URIError%","%WeakMap%",
   "%WeakRef%","%WeakSet%","%WrapForValidIteratorPrototype%","%escape%",
   "%unescape%","%Intl%","%Intl.Collator%","%Intl.DateTimeFormat%",
   "%Intl.DisplayNames%","%Intl.DurationFormat%","%Intl.ListFormat%","%Intl.Locale%",
   "%Intl.NumberFormat%","%Intl.PluralRules%","%Intl.RelativeTimeFormat%","%Intl.Segmenter%",
   "%IntlSegmentIteratorPrototype%","%IntlSegmentsPrototype%","%Temporal%"
];
const variable = {global:"gO",intrinsic:"intrinsicArray"};
function expected(ctx,path,kind) {
  if (kind === "global") {
    assert.equal(ctx.__globalObject,ctx.globalThis,path);
    assert.equal(typeof ctx.__globalObject,"object",path);
    return ctx.globalThis;
  }
  assert.equal("WellKnownIntrinsicObjects" in ctx,false,path);
  const table = new Script("WellKnownIntrinsicObjects").runInContext(ctx,{timeout:1000});
  assert.equal(Array.isArray(table),true,path);
  assert.deepEqual(Array.from(table,x=>x.name),names,path);
  assert.equal(table[1].source,"Array",path);
  assert.equal(table[1].value,ctx.Array,path);
  assert.equal(table[4].source,"",path);
  assert.equal(Object.hasOwn(table[4],"value"),true,path);
  assert.equal(table[4].value,undefined,path);
  assert.equal(names.includes("%NotSoWellKnownIntrinsicObject%"),false,path);
  return ctx.Array;
}
function runTrace(row,mode,spec,source) {
  const {path}=row;
  controls.get(spec.profile).trace(row,mode,spec,source,ctx=>{
    const wanted=expected(ctx,path,spec.kind);
    const calls=[];
    const name=spec.kind==="global"?"fnGlobalObject":"getWellKnownIntrinsicObject";
    ctx[name]=new Proxy(ctx[name],{
      apply(fn,self,args) {
        const event={args:[...args]};
        calls.push(event);
        try {
          event.result=Reflect.apply(fn,self,args);
          return event.result;
        } catch (error) {
          event.error=error;
          throw error;
        }
      }
    });
    return result=>{
      assert.equal(result,undefined,path);
      assert.equal(ctx[variable[spec.kind]],wanted,path);
      assert.equal(calls[0].result,wanted,path);
      if (spec.kind==="global") {
        assert.equal(calls.length,1,path);
        assert.deepEqual(calls[0].args,[],path);
        return;
      }
      assert.deepEqual(calls.map(c=>c.args),[["%Array%"],["%AsyncFromSyncIteratorPrototype%"],
        ["%NotSoWellKnownIntrinsicObject%"]],path);
      const msgs=["this implementation could not obtain %AsyncFromSyncIteratorPrototype%",
        "unknown well-known intrinsic %NotSoWellKnownIntrinsicObject%"];
      const errors=calls.slice(1).map(c=>c.error);
      assert.notEqual(errors[0],errors[1],path);
      for (const [i,e] of errors.entries()) {
        assert.equal(Object.getPrototypeOf(e),ctx.Test262Error.prototype,path);
        assert.equal(e.constructor,ctx.Test262Error,path);
        assert.equal(e.message,msgs[i],path);
      }
    };
  });
}

function prepare(ctx,row,mode,spec,source) {
  const {path}=row;
  controls.get(spec.profile).requireSource(row,spec,source);
  assert.ok(permitsEval(row,spec.profile),path);
  const wanted=expected(ctx,path,spec.kind);
  assert.equal(variable[spec.kind] in ctx,false,path);
  return result=>{
    assert.equal(result,undefined,path);
    bindings(ctx,path,Object.values(variable),new Map([[variable[spec.kind],wanted]]));
    assert.equal(expected(ctx,path,spec.kind),wanted,path);
    runTrace(row,mode,spec,source);
  };
}
const pick = kind => makeObserver(new Map([...cases].filter(([,spec]) => spec.kind === kind)),prepare);
export const harnessGlobalThis=pick("global");
export const harnessGlobalIntrinsic=pick("intrinsic");
