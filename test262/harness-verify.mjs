import assert from "node:assert/strict";
import { sha256 } from "./inventory.mjs";
import { makeObserver } from "./try-flow.mjs";

import { tracePropertyCalls } from "./harness-restore.mjs";

const cases = new Map([
  ["test/harness/verifyProperty-arguments.js",{kind:"arguments",
    sha256:"33c2d745aee9b907daee07a0e655b4edb5ebe0c9478a7eae4749a54bafbfb909"}],
  ["test/harness/verifyProperty-desc-is-not-object.js",{kind:"desc-is-not-object",
    sha256:"dd1eae70bcd521f921b28ff44fee80db1b74218ba1a728e64770a4245aa978fd"}],
  ["test/harness/verifyProperty-noproperty.js",{kind:"noproperty",
    sha256:"050535efaa88d3331c75f80e9c8f15d73e6db552f28173992e0475970743006a"}],
  ["test/harness/verifyProperty-same-value.js",{kind:"same-value",
    sha256:"aa8185580cac39ad627a32f0f544fddeb6323425136e9494d807f991bf5a019b"}],
  ["test/harness/verifyProperty-undefined-desc.js",{kind:"undefined-desc",
    sha256:"b5f3fe4fdcb2d3e261f58ec59978a0ce0a03f441f1cb20f677f67983df837831"}],
  ["test/harness/verifyProperty-value-error.js",{kind:"value-error",
    sha256:"1804ffa180b67ef552797a78c3bff08d8cb8b889a126b97ff1aebdec983ba071"}],
]);

export const verifyFeatures = path => cases.get(path).kind==="desc-is-not-object" ? ["Symbol"] : [];

const schedule = {
  arguments:"fff",
  "desc-is-not-object":"fffff",
  noproperty:"ff",
  "same-value":"ttf",
  "undefined-desc":"tff",
  "value-error":"f"
};

export const harnessVerify = makeObserver(cases,(ctx,row,_mode,{kind}) => result => {
  assert.equal(result,undefined,row.path);
  if (kind==="value-error") assert.equal(ctx.threw,true,row.path);
  if (kind==="same-value") {
    assert.equal(ctx.obj.a,NaN,row.path);
    assert.equal(ctx.obj.b,-0,row.path);
  }
});

export function traceHarnessVerify(ctx,script,path) {
  const {kind} = cases.get(path);
  const events = tracePropertyCalls(ctx,script,path,undefined);
  assert.equal(events.map(e=>e.error?"f":"t").join(""),schedule[kind],path);
  for (const {error,result,steps,before,after} of events) {
    assert.deepEqual(steps,[],path);
    assert.deepEqual(after,before,path);
    if (error) {
      assert.equal(Object.getPrototypeOf(error),ctx.Test262Error.prototype,path);
      assert.equal(error.constructor,ctx.Test262Error,path);
    } else assert.equal(result,true,path);
  }
  switch (kind) {
    case "arguments":
      assert.deepEqual(events.map(e=>e.args.length),[0,1,2],path);
      assert.equal(events[1].args[0],ctx.Object,path);
      assert.equal(events[2].args[0],ctx.Object,path);
      assert.equal(events[2].args[1],"foo",path);
      break;
    case "desc-is-not-object":
      for (const {before,args} of events) {
        assert.equal(before.value,42,path);
        assert.equal(args[0],ctx.sample,path);
        assert.equal(args[1],"foo",path);
      }
      assert.deepEqual(events.slice(0,4).map(e=>e.args[2]),["configurable",true,42,null],path);
      assert.equal(typeof events[4].args[2],"symbol",path);
      assert.equal(events[4].args[2].description,"1",path);
      break;
    case "noproperty":
      assert.equal(events[0].args[0],ctx.Object,path);
      assert.equal(events[0].before,undefined,path);
      assert.equal(events[1].before,undefined,path);
      assert.equal(events[1].args[0].hasOwnProperty,ctx.Object.prototype.hasOwnProperty,path);
      break;
    case "same-value":
      assert.deepEqual(events.map(e=>e.args[2].value),[NaN,-0,0],path);
      assert.deepEqual(events.map(e=>e.before.value),[NaN,-0,-0],path);
      break;
    case "undefined-desc":
      for (const {args} of events) {
        assert.equal(args.length,3,path);
        assert.equal(args[2],undefined,path);
      }
      assert.equal(events[0].before,undefined,path);
      assert.equal(Object.hasOwn(events[1].before,"value"),true,path);
      assert.equal(events[1].before.value,undefined,path);
      assert.equal(typeof events[2].before.get,"function",path);
      break;
    case "value-error":
      assert.equal(events[0].before.value,1,path);
      assert.equal(events[0].args[2].value,2,path);
      assert.equal(events[0].error.message,"prop descriptor value should be 2; prop value should be 2",path);
      assert.equal(ctx.threw,true,path);
      break;
    default: assert.fail(path);
  }
}
