import assert from "node:assert/strict";
import { sha256 } from "./inventory.mjs";
import { makeObserver } from "./try-flow.mjs";
import { requireAssertionHelpers } from "./harness-self.mjs";

const cases = new Map([
  ["test/harness/compare-array-arguments.js",{kind:"arguments",
    sha256:"d4709b658822c7910923beca8ae4f20292396b55b5047c68a32ed1dc9e9b7e35"}],
  ["test/harness/compare-array-arraylike.js",{kind:"arraylike",
    sha256:"b06ad82affcc364cdf1b43138fbde04840f9f23a443e78a45b5704ab9301a610"}],
  ["test/harness/compare-array-different-elements.js",{kind:"different-elements",
    sha256:"90295f9095cb855a3161726f9ef2d867cc31635eb68303b71a9107c409e74edf"}],
  ["test/harness/compare-array-different-length.js",{kind:"different-length",
    sha256:"8aa9672d8690847d164d1b0e5655ed619f6248bf26be9ef393b409ba84b10294"}],
  ["test/harness/compare-array-empty.js",{kind:"empty",
    sha256:"3cdbdd664ed2064e2f06a734562e170869a9fce2a1b81a8b50adb73b6ee04bbe"}],
  ["test/harness/compare-array-falsy-arguments.js",{kind:"falsy-arguments",
    sha256:"e003b43de9cdfddb0746350eae615ba141cec9e9b55444e44a3a959c3aaa4414"}],
  ["test/harness/compare-array-message.js",{kind:"message",
    sha256:"d1a4ca5cd9c76420131acbeff537af6680295a30fa1294e85db259143b5d0f47"}],
  ["test/harness/compare-array-same-elements-different-order.js",{kind:"same-elements-different-order",
    sha256:"f82dcb2c84ba8e17935625c27418a5d0d63b8d753bf71069a1eac68a3d773fcc"}],
  ["test/harness/compare-array-same-elements-same-order.js",{kind:"same-elements-same-order",
    sha256:"97284d16c8752cbabe1d72083e8fcb4118ba99399814c670abae2ccf51b9610e"}],
  ["test/harness/compare-array-samevalue.js",{kind:"samevalue",
    sha256:"e470abf9c74da19ee617a5010b0c2339567b53cb150127fa36fc258d6393a454"}],
  ["test/harness/compare-array-sparse.js",{kind:"sparse",
    sha256:"fa207359a5a02f0502cc6cc644b61b54c0e478f5c67e51bef624ba1111cb840f"}],
  ["test/harness/compare-array-symbol.js",{kind:"symbol",
    sha256:"36d2dfd7e098ce2cc1be11c5d53e721b95a2fd66d475a13911a992e1cf05752f"}],
]);

export function requireArrayHelpers(harness) {
  requireAssertionHelpers(harness);
  assert.equal(sha256(harness.get("compareArray.js")),
    "3330423fe116cd96db70077d194471319ae9767ba1c8e2f73d7c133c5204509d");
}

export function arrayFeatures(path) {
  const {kind} = cases.get(path);
  return kind==="message" ? ["BigInt","Symbol"] : kind==="symbol" ? ["Symbol"] : [];
}

const schedule = {
  arguments:"ttff", arraylike:"ttff", "different-elements":"f", "different-length":"ff",
  empty:"t", "falsy-arguments":"fffff", message:"t".repeat(13),
  "same-elements-different-order":"f", "same-elements-same-order":"t",
  samevalue:"tf", sparse:"tffff", symbol:"f"
};

export const harnessArray = makeObserver(cases,(ctx,row,_mode,spec) => {
  assert.equal(typeof ctx.assert.compareArray,"function",row.path);
  assert.equal(typeof ctx.compareArray.format,"function",row.path);
  return result => {
    assert.equal(result,undefined,row.path);
    if (spec.kind==="symbol") assert.equal(ctx.threw,true,row.path);
  };
});

function record(ctx,path,value) {
  const array = ctx.Array.isArray(value);
  const proto = Object.getPrototypeOf(value);
  if (array) assert.equal(proto,ctx.Array.prototype,path);
  else assert.equal(proto,ctx.Object.prototype,path);
  const length = Object.getOwnPropertyDescriptor(value,"length");
  assert.ok(length && Object.hasOwn(length,"value"),path);
  const n = length.value;
  assert.ok(Number.isSafeInteger(n) && n>=0 && n<=7,path);
  const own = [], entries = [];
  for (let i=0;i<n;i++) {
    const d = Object.getOwnPropertyDescriptor(value,i);
    own.push(!!d);
    if (d) assert.ok(Object.hasOwn(d,"value"),path);
    else assert.equal(i in value,false,path);
    entries.push(d?.value);
  }
  return {array,entries,own,display:"[" + entries.map((x,i)=>own[i]?String(x):"").join(", ") + "]"};
}

function inspect(ctx,path,event) {
  const {args:[a,b,msg],steps,formats,threw} = event;
  const suffix = msg===undefined ? "" : String(msg);
  const expected = [];
  let failure;
  if (a==null || b==null) {
    const side = a==null ? "Actual" : "Expected";
    failure = side + " argument [" + String(a==null?a:b) + "] shouldn't be primitive. " + suffix;
    assert.equal(formats.length,0,path);
  } else {
    const left = record(ctx,path,a), right = record(ctx,path,b);
    let same = left.entries.length===right.entries.length;
    for (let i=0;same && i<left.entries.length;i++) {
      const x = left.entries[i], y = right.entries[i];
      same = Object.is(y,x);
      expected.push({x,y,same});
    }
    if (same) assert.equal(formats.length,0,path);
    else {
      assert.equal(formats.length,2,path);
      assert.equal(formats[0].value,a,path);
      assert.equal(formats[1].value,b,path);
      assert.equal(formats[0].text,left.display,path);
      assert.equal(formats[1].text,right.display,path);
      failure = "Actual " + left.display + " and expected " + right.display +
        " should have the same contents. " + suffix;
    }
  }
  assert.equal(steps.length,expected.length,path);
  expected.forEach(({x,y,same},i) => {
    const step = steps[i];
    assert.equal(step.args.length,2,path);
    assert.equal(step.args[0],y,path);
    assert.equal(step.args[1],x,path);
    assert.equal(step.result,same,path);
  });
  assert.equal(threw,failure!==undefined,path);
  if (threw) {
    assert.equal(event.error.constructor,ctx.Test262Error,path);
    assert.equal(Object.getPrototypeOf(event.error),ctx.Test262Error.prototype,path);
    assert.equal(event.error.message,failure,path);
  } else assert.equal(event.result,undefined,path);
}

// Only this second realm is instrumented. Validate after the script
// completes so an expected exception cannot swallow a failed observation.
export function traceHarnessArray(ctx,script,path) {
  const {kind} = cases.get(path), events = [];
  let active;
  function wrap(owner,key,observe) {
    const d = Object.getOwnPropertyDescriptor(owner,key);
    Object.defineProperty(owner,key,{...d,value:new Proxy(d.value,{apply:observe})});
  }
  wrap(ctx.assert,"_isSameValue",(fn,self,args) => {
    const result = Reflect.apply(fn,self,args);
    active?.steps.push({args,result});
    return result;
  });
  wrap(ctx.compareArray,"format",(fn,self,args) => {
    const text = Reflect.apply(fn,self,args);
    active?.formats.push({value:args[0],text});
    return text;
  });
  wrap(ctx.assert,"compareArray",(fn,self,args) => {
    const event = {args,steps:[],formats:[],threw:false};
    events.push(event);
    active = event;
    try {
      event.result = Reflect.apply(fn,self,args);
      return event.result;
    } catch (error) {
      event.threw = true;
      event.error = error;
      throw error;
    } finally {
      active = null;
    }
  });
  assert.equal(script.runInContext(ctx,{timeout:1000}),undefined,path);
  assert.equal(events.map(e=>e.threw?"f":"t").join(""),schedule[kind],path);
  events.forEach(e=>inspect(ctx,path,e));
  if (kind==="arguments" || kind==="arraylike") {
    const target = events[0].args[0];
    const tag = kind==="arguments" ? "[object Arguments]" : "[object Object]";
    assert.equal(ctx.Object.prototype.toString.call(target),tag,path);
    for (let i=1;i<4;i++) assert.equal(events[i].args[i%2],target,path);
    assert.deepEqual(record(ctx,path,target).entries,[0,"a",undefined],path);
  } else if (kind==="symbol") {
    const [a,b] = events[0].args;
    assert.equal(a[0].description,undefined,path);
    assert.equal(b[0].description,"desc",path);
    assert.notEqual(a[0],b[0],path);
    assert.equal(ctx.threw,true,path);
  } else if (kind==="message") {
    assert.deepEqual(events.map(e=>typeof e.args[2]),
      ["boolean","number","bigint","function","string","symbol","object","object",
        "number","number","number","number","number"],path);
  }
}
