import assert from "node:assert/strict";
import { makeObserver, noFailure } from "./try-flow.mjs";
import { pinned, select, scripts } from "./function-checked.mjs";

const cases = new Map([
  ["test/built-ins/AggregateError/cause-property.js",{"sha256":"105409164ee0d6a61a21bd1ff06d6a36c9823966c184844bd68a21d494b80d51","kind":"aggregate","probes":3,"profile":"errorCause"}],
  ["test/built-ins/Error/cause_property.js",{"sha256":"abf4f8349c912faab9835a03c09f35985149d476ae30bc5cefd9e2dada0cff12","kind":"cause","probes":3,"profile":"errorCause"}],
  ["test/built-ins/Error/message_property.js",{"sha256":"20ccafb150e8ce98d2e8f33befda15461a40148613e4b089a29d843bc4225018","kind":"message","probes":2,"profile":"errorCause"}],
  ["test/built-ins/NativeErrors/cause_property_native_error.js",{"sha256":"567f212d62e531888bea4e2160c5f021bceb0d62fa6cb2371b756e1bd2e41497","kind":"cause","probes":28,"profile":"errorCauseNative"}],
  ["test/built-ins/NativeErrors/message_property_native_error.js",{"sha256":"dbbb4fcf9b6e05c003f212c596fe01f97e13ee36ee79a46dfdb9bf510b6849be","kind":"message","probes":28,"profile":"errorCauseNative"}],
]);

const mode = {flags:[],modes:["sloppy","strict"]};
const helper = ["propertyHelper.js","e2c648048dd2e51b393f1a65391d7348e148ac3646b38f34ae169790f513692e"];
const constructors = ["nativeErrors.js","601b5841cc3df18b72c3b5ce35c4d737acb3843c733b786991461ec5a6184508"];
const main = pinned(cases,new Map([
  ["errorCause",{...mode,includes:[helper[0]]}]
]),new Map([...scripts,helper]));
const native = pinned(cases,new Map([
  ["errorCauseNative",{...mode,includes:[helper[0],constructors[0]]}]
]),new Map([...scripts,helper,constructors]));
function gate(profile) {
  return profile === "errorCauseNative" ? native : main;
}
export function verifyEval(row,profile,harness) {
  return gate(profile).verifyEval(row,profile,harness);
}
export function requireSource(row,spec,source) {
  gate(spec.profile).requireSource(row,spec,source);
}

function hidden(target,key,value,path) {
  const d = Object.getOwnPropertyDescriptor(target,key);
  assert.ok(d && Object.hasOwn(d,"value"),path);
  assert.equal(d.value,value,path);
  assert.equal(d.writable,true,path);
  assert.equal(d.enumerable,false,path);
  assert.equal(d.configurable,true,path);
}

const families = ["Error","EvalError","RangeError","ReferenceError","SyntaxError","TypeError","URIError"];

function monitor(ctx,row,mode,spec,source) {
  requireSource(row,spec,source);
  const {path} = row;
  const finish = noFailure(ctx,path);
  const all = spec.profile === "errorCauseNative";
  const message = spec.kind === "message";
  const aggregate = spec.kind === "aggregate";
  const targets = all ? families.map(k => ctx[k]) : [aggregate ? ctx.AggregateError : ctx.Error];
  const methods = message ? (all ?
    ["verifyEqualTo","verifyNotEnumerable","verifyWritable","verifyConfigurable"] :
    ["verifyEqualTo","verifyProperty"]) : Array(all ? 4 : 3).fill("verifyProperty");
  const objects = new Set(), causes = new Set(), arrays = new Set();
  let calls = 0;
  if (all) {
    assert.equal(ctx.nativeErrors.length,targets.length,path);
    for (let i = 0; i < targets.length; ++i) assert.equal(ctx.nativeErrors[i],targets[i],path);
  }
  for (const name of new Set(methods)) {
    ctx[name] = new Proxy(ctx[name],{
      apply(fn,self,args) {
        const probe = calls % methods.length;
        const i = Math.floor(calls / methods.length);
        const [receiver,prop,desc] = args;
        assert.equal(name,methods[probe],path);
        assert.equal(args.length,["verifyProperty","verifyEqualTo"].includes(name) ? 3 : 2,path);
        assert.equal(prop,message ? "message" : "cause",path);
        assert.equal(Object.getPrototypeOf(receiver),targets[i].prototype,path);
        if (all) {
          assert.equal(ctx.i,i,path);
          assert.equal(ctx.nativeError,targets[i],path);
        }
        if (!message || probe === 0) {
          assert.ok(!objects.has(receiver),path);
          objects.add(receiver);
        }
        if (probe === 0 || message) assert.equal(ctx.error,receiver,path);
        assert.equal(ctx.message,"my-message",path);
        hidden(receiver,"message",ctx.message,path);
        if (aggregate) {
          const result = receiver.errors;
          hidden(receiver,"errors",result,path);
          assert.ok(Array.isArray(result) && Array.isArray(ctx.errors),path);
          assert.equal(result.length,0,path);
          assert.equal(ctx.errors.length,0,path);
          assert.notEqual(result,ctx.errors,path);
          assert.ok(!arrays.has(result),path);
          arrays.add(result);
        }
        if (message) {
          assert.equal(Object.hasOwn(receiver,"cause"),false,path);
          if (probe === 0) assert.equal(desc,ctx.message,path);
        } else if (probe === 0) {
          assert.equal(ctx.cause.message,"my-cause",path);
          assert.ok(!causes.has(ctx.cause),path);
          causes.add(ctx.cause);
          assert.equal(desc.value,ctx.cause,path);
          hidden(receiver,"cause",ctx.cause,path);
        } else if (probe === 2) {
          assert.deepEqual(Reflect.ownKeys(desc),["value"],path);
          assert.equal(desc.value,undefined,path);
          hidden(receiver,"cause",undefined,path);
        } else {
          assert.equal(desc,undefined,path);
          assert.equal(Object.hasOwn(receiver,"cause"),false,path);
        }
        const result = Reflect.apply(fn,self,args);
        assert.equal(result,name === "verifyProperty" ? true : undefined,path);
        if (message) {
          if (probe === methods.length-1) assert.equal(Object.hasOwn(receiver,prop),false,path);
          else hidden(receiver,prop,ctx.message,path);
        } else {
          hidden(receiver,"message",ctx.message,path);
          assert.equal(Object.hasOwn(receiver,prop),probe===2,path);
        }
        calls++;
        return result;
      }
    });
  }
  return out => {
    finish();
    // verifyProperty returns true. The native message loop finishes with
    // verifyConfigurable, whose normal completion carries undefined.
    assert.equal(out,message && all ? undefined : true,path);
    assert.equal(calls,spec.probes,path);
    assert.equal(objects.size,message ? targets.length : calls,path);
    assert.equal(causes.size,message ? 0 : targets.length,path);
    assert.equal(arrays.size,aggregate ? calls : 0,path);
    if (all) assert.equal(ctx.i,targets.length,path);
  };
}

export const errorCause = makeObserver(select(cases,"errorCause"),monitor);
export const errorCauseNative = makeObserver(select(cases,"errorCauseNative"),monitor);
