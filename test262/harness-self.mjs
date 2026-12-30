import assert from "node:assert/strict";
import { Script } from "node:vm";
import { sha256 } from "./inventory.mjs";
import { factoryHost } from "./realm.mjs";
import { makeObserver } from "./try-flow.mjs";

const cases = new Map([
  ["test/harness/assert-false.js",{kind:"false",
    sha256:"a3db89126876520af4b76d510c0cf56af9da8a0c93f13a098fecc92ec13b2c63"}],
  ["test/harness/assert-notsamevalue-nan.js",{kind:"notsamevalue-nan",
    sha256:"90ea0bce5e827f281d92210e65626b21cd44c63e07b955dc396b591e411444cd"}],
  ["test/harness/assert-notsamevalue-objects.js",{kind:"notsamevalue-objects",
    sha256:"907355053aa5e270b7f95ff43667ba1c8e568ac5fc6b46dd3f49256092c82c89"}],
  ["test/harness/assert-notsamevalue-tostring.js",{kind:"notsamevalue-tostring",
    sha256:"f5da07853bf0f1f38858ad905a1d355d033c18985bb19af321626a24972aefa4"}],
  ["test/harness/assert-obj.js",{kind:"obj",
    sha256:"a2224d63bc92769835b1c065097b2e288a48f2d44bbfefeea3b0ad432a66c9de"}],
  ["test/harness/assert-samevalue-objects.js",{kind:"samevalue-objects",
    sha256:"7962e576530f299a357c52eed6ccf7d105d8cccf497fa7d7ed82920a98cdd300"}],
  ["test/harness/assert-samevalue-same.js",{kind:"samevalue-same",
    sha256:"0e17c104edde6398e026f227c9c174b7932955508ad2dbd4abac5c5c5839ec9f"}],
  ["test/harness/assert-samevalue-tostring.js",{kind:"samevalue-tostring",
    sha256:"fc430f990a6b367f44115d124abe10a84d69d1756492884035ddb67edd0478f0"}],
  ["test/harness/assert-samevalue-zeros.js",{kind:"samevalue-zeros",
    sha256:"53c7e07c6148d6671141b0bd72d5bb3ea38cc23dca9b19410564f5df660884e2"}],
  ["test/harness/assert-throws-custom-typeerror.js",{kind:"throws-custom-typeerror",
    sha256:"6fa0d0003546706e3d5ddc4ed5fae2a5416b5bf53586613acc726af3a50a1e30"}],
  ["test/harness/assert-throws-custom.js",{kind:"throws-custom",
    sha256:"c1ad14b23d58dbeb980f3663d432e808ec36a4009b7b6cb8eb92a33fc5684c10"}],
  ["test/harness/assert-throws-incorrect-ctor.js",{kind:"throws-incorrect-ctor",
    sha256:"b0ad2a82f0359db616f878323a6dcfa9cdfbae7019bd3fbd585beafa7f5d2e74"}],
  ["test/harness/assert-throws-native.js",{kind:"throws-native",
    sha256:"f18d6c55f1e4c7fac6a51d45a0e98406fcc621bd7c989f2a5293ed0d787110ea"}],
  ["test/harness/assert-throws-no-arg.js",{kind:"throws-no-arg",
    sha256:"b3b35784c3149963359621dc12276723fa3e31205f6ebe6fc5fd7484697e1d6f"}],
  ["test/harness/assert-throws-no-error.js",{kind:"throws-no-error",
    sha256:"c5736d77a95086de02c0f6d2e39ae0459b3c09ba6989f249143caba91d3d825a"}],
  ["test/harness/assert-throws-null-fn.js",{kind:"throws-null-fn",
    sha256:"301f3631098a17b6bb2b90f5ff4764d8ca807d53f27253b4d2a663787fd6db33"}],
  ["test/harness/assert-throws-null.js",{kind:"throws-null",
    sha256:"3f7b54f3075d78a3bb8ad6bbbf9632c486ac3f7e7fe15a77cda822dbfbea5c35"}],
  ["test/harness/assert-throws-primitive.js",{kind:"throws-primitive",
    sha256:"97ffd061216e1cb23fe2b8556e4ca27178e2b90314606a15cf9ddaefd81ddceb"}],
  ["test/harness/assert-throws-same-realm.js",{kind:"throws-same-realm",
    sha256:"86184104e2968586c40702fdb0737a82a503c2d8cc951e0f973192387737f309"}],
  ["test/harness/assert-throws-single-arg.js",{kind:"throws-single-arg",
    sha256:"0b690f3cb15897cb763319d41459fefece11584c680f9b60f13111466893b596"}],
  ["test/harness/assert-tostring.js",{kind:"tostring",
    sha256:"76f8c8fbb7abcffc3eed05daf0b64f09d5c7bfce9b867e65b524e817fa5ecdee"}],
  ["test/harness/sta.js",{kind:"sta",
    sha256:"5adf708d9269525aca13fbb2823448e5f02770d690e0a6e8ff0d0856ed52e03c"}],
]);

const helpers = new Map([
  ["assert.js","206e274ca325eb8a652e3911c3fbd090e2480d11ed7579dc17a5d17a2360ed48"],
  ["sta.js","1930c54af79455c484799f43e9a28e2b2f15c40d0917c9941ca54e26db243f35"],
]);

export function requireAssertionHelpers(harness) {
  for (const [key,digest] of helpers)
    assert.equal(sha256(harness.get(key)),digest,"unexpected assertion helper " + key);
}

const foreign = "throws-same-realm";
const asyncSite = kind => kind.endsWith("tostring");
export function selfFeatures(path) {
  const {kind} = cases.get(path);
  return asyncSite(kind) ? ["async-functions"] : [];
}

const direct = new Set(["sta","samevalue-same","notsamevalue-objects","throws-custom","throws-native"]);
function prepare(ctx,{kind},path) {
  assert.ok(!Object.hasOwn(ctx,"threw"),path);
  assert.equal(ctx.Test262Error.prototype.constructor,ctx.Test262Error,path);
  const verify = kind === foreign ? factoryHost(ctx,1) : null;
  return result => {
    assert.equal(result,undefined,path);
    verify?.();
    if (direct.has(kind)) assert.ok(!Object.hasOwn(ctx,"threw"),path);
    else assert.equal(Object.getOwnPropertyDescriptor(ctx,"threw")?.value,true,path);
    if (kind === foreign || kind === "throws-custom-typeerror")
      assert.equal(ctx.intrinsicTypeError,ctx.TypeError,path);
    if (asyncSite(kind)) {
      const prototype = new Script("Object.getPrototypeOf(async function(){})")
        .runInContext(ctx,{timeout:1000});
      assert.equal(ctx.asyncFunProto,prototype,path);
      assert.equal(typeof prototype,"object",path);
    }
  };
}

// The ordinary run observes only the host hook and the final bindings.
export const harnessSelf = makeObserver(cases,(ctx,row,mode,spec) => prepare(ctx,spec,row.path));

const nativeNames = ["Error","EvalError","RangeError","ReferenceError","SyntaxError","TypeError","URIError"];
const nonFunction = "assert.throws requires two arguments: the error constructor and a function to run";
const sameName = "Expected a TypeError but got a different error constructor with the same name";

function throwEvents(ctx,path,kind,records,check) {
  function callback(index,expected,actual,message) {
    const {args,steps} = check(index,"throws",message);
    assert.equal(args[0],expected,path);
    assert.equal(typeof args[1],"function",path);
    assert.equal(steps.length,1,path);
    assert.equal(steps[0].threw,true,path);
    const value = steps[0].value;
    if (typeof actual === "function") {
      assert.equal(Object.getPrototypeOf(value),actual.prototype,path);
      assert.equal(value.constructor,actual,path);
    } else assert.equal(value,actual,path);
  }
  switch (kind) {
    case "throws-native":
      assert.equal(records.length,nativeNames.length,path);
      nativeNames.forEach((k,i)=>callback(i,ctx[k],ctx[k]));
      break;
    case "throws-custom":
      assert.equal(records.length,1,path);
      assert.equal(ctx.MyError.name,"MyError",path);
      callback(0,ctx.MyError,ctx.MyError);
      break;
    case "throws-custom-typeerror": {
      assert.equal(records.length,3,path);
      const local = records[0].args[0];
      assert.notEqual(local,ctx.TypeError,path);
      assert.equal(local.name,ctx.TypeError.name,path);
      callback(0,local,local);
      callback(1,ctx.TypeError,local,sameName);
      callback(2,local,ctx.TypeError,sameName);
      break;
    }
    case foreign:
      assert.equal(records.length,1,path);
      assert.notEqual(ctx.realmGlobal.TypeError,ctx.TypeError,path);
      callback(0,ctx.TypeError,ctx.realmGlobal.TypeError,sameName);
      break;
    case "throws-incorrect-ctor":
      assert.equal(records.length,1,path);
      callback(0,ctx.Error,ctx.TypeError,"Expected a Error but got a TypeError");
      break;
    case "throws-null":
    case "throws-primitive":
      assert.equal(records.length,1,path);
      callback(0,ctx.Error,kind === "throws-null" ? null : 3,"Thrown value was not an object!");
      break;
    case "throws-no-error": {
      assert.equal(records.length,1,path);
      const {steps,args} = check(0,"throws","Expected a Error to be thrown but no exception was thrown at all");
      assert.equal(args[0],ctx.Error,path);
      assert.deepEqual(steps,[{threw:false,value:undefined}],path);
      break;
    }
    case "throws-no-arg":
    case "throws-single-arg": {
      assert.equal(records.length,1,path);
      const {steps,args} = check(0,"throws",nonFunction);
      assert.equal(args.length,kind === "throws-no-arg" ? 0 : 1,path);
      if (args.length) assert.equal(typeof args[0],"function",path);
      assert.equal(steps.length,0,path);
      break;
    }
    case "throws-null-fn":
      assert.equal(records.length,3,path);
      for (let i=0;i<3;i++) {
        const {steps,args} = check(i,"throws",nonFunction);
        assert.equal(args[0],ctx.TypeError,path);
        assert.equal(steps.length,0,path);
        if (i===1) assert.equal(Object.getPrototypeOf(args[1]),ctx.Object.prototype,path);
        else assert.equal(args[1],i ? "" : null,path);
      }
      break;
    default: assert.fail(path);
  }
}

// Use a separate realm for instrumentation. Save observations and check
// them after the Script finishes so a catch cannot mask a bad observation.
export function traceHarnessSelf(ctx,script,path) {
  const spec = cases.get(path), {kind} = spec, finish = prepare(ctx,spec,path);
  const records = [];
  function instrument(fn,op) {
    return new Proxy(fn,{
      apply(target,receiver,args) {
        const event = {op,args:Array.from(args),steps:[],threw:false};
        records.push(event);
        let input = args;
        if (op==="throws" && typeof args[1]==="function") {
          input = args.slice();
          input[1] = new Proxy(args[1],{
            apply(cb,self,params) {
              try {
                const value = Reflect.apply(cb,self,params);
                event.steps.push({threw:false,value});
                return value;
              } catch (value) {
                event.steps.push({threw:true,value});
                throw value;
              }
            }
          });
        }
        try {
          event.result = Reflect.apply(target,receiver,input);
          return event.result;
        } catch (error) {
          event.threw = true;
          event.error = error;
          throw error;
        }
      }
    });
  }
  for (const k of ["sameValue","notSameValue","throws"]) ctx.assert[k] = instrument(ctx.assert[k],k);
  ctx.assert = instrument(ctx.assert,"assert");
  finish(script.runInContext(ctx,{timeout:1000}));
  const errors = new Set();
  function check(index,op,message) {
    const e = records[index];
    assert.equal(e.op,op,path);
    assert.equal(e.threw,message!==undefined,path);
    if (e.threw) {
      assert.equal(Object.getPrototypeOf(e.error),ctx.Test262Error.prototype,path);
      assert.equal(e.error.constructor,ctx.Test262Error,path);
      assert.ok(!errors.has(e.error),path);
      errors.add(e.error);
      assert.equal(e.error.message,message,path);
    } else assert.equal(e.result,undefined,path);
    return e;
  }
  if (kind.startsWith("throws-")) return throwEvents(ctx,path,kind,records,check);
  if (kind==="sta") {
    assert.equal(records.length,4,path);
    for (let i=0;i<4;i++) assert.deepEqual(check(i,"assert").args,[true],path);
    return;
  }
  if (kind==="samevalue-same") {
    assert.equal(records.length,7,path);
    assert.equal(Object.getPrototypeOf(ctx.obj),ctx.Object.prototype,path);
    [undefined,null,0,1,"","s",ctx.obj].forEach((x,i)=>
      assert.deepEqual(check(i,"sameValue").args,[x,x],path));
    const pair = records.at(-1).args;
    assert.equal(pair[0],pair[1],path);
    assert.equal(pair[0],ctx.obj,path);
    return;
  }
  assert.equal(records.length,kind==="samevalue-zeros"?2:1,path);
  const object = "[object Object]", asyncTag = "[object AsyncFunction]";
  if (["obj","false","tostring"].includes(kind)) {
    const text = kind==="obj" ? object : kind==="false" ? "false" : asyncTag;
    const [actual] = check(0,"assert","Expected true but got " + text).args;
    if (kind==="obj") assert.equal(Object.getPrototypeOf(actual),ctx.Object.prototype,path);
    else assert.equal(actual,kind==="false" ? false : ctx.asyncFunProto,path);
    return;
  }
  const different = kind.startsWith("notsamevalue-");
  const pair = ({
    "samevalue-zeros":["0","-0"],
    "samevalue-objects":[object,object],
    "notsamevalue-objects":[object,object],
    "notsamevalue-nan":["NaN","NaN"],
    "samevalue-tostring":[asyncTag,"1"],
    "notsamevalue-tostring":[asyncTag,asyncTag],
  })[kind];
  const message = "Expected SameValue(«" + pair[0] + "», «" + pair[1] + "») to be " + !different;
  const [actual,expected] = check(0,different?"notSameValue":"sameValue",
    kind==="notsamevalue-objects"?undefined:message).args;
  if (kind.endsWith("-objects")) {
    for (const o of [actual,expected]) assert.equal(Object.getPrototypeOf(o),ctx.Object.prototype,path);
    assert.notEqual(actual,expected,path);
  } else if (asyncSite(kind)) {
    assert.equal(actual,ctx.asyncFunProto,path);
    assert.equal(expected,different ? ctx.asyncFunProto : 1,path);
  } else if (kind==="samevalue-zeros") {
    assert.ok(Object.is(actual,0) && Object.is(expected,-0),path);
    assert.deepEqual(check(1,"notSameValue").args,[message.indexOf("-0"),-1],path);
  } else assert.ok(Number.isNaN(actual) && Number.isNaN(expected),path);
}
