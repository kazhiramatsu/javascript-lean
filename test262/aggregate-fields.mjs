import assert from "node:assert/strict";
import { makeObserver, noFailure, sameChecks } from "./try-flow.mjs";
import { pinned, select, scripts } from "./function-checked.mjs";

const cases = new Map([
  ["test/built-ins/AggregateError/message-method-prop-cast.js",{"sha256":"a2f6b97f70afe49023f20e85b5aa7d6af10a51889e3a8e28c664e64e661eb872","kind":"mixed","probes":5,"profile":"aggregateFieldsProperty"}],
  ["test/built-ins/AggregateError/message-method-prop.js",{"sha256":"e16238c3c5e025bc229fd80748469bc8a4a5257120762288221aa28dd878f454","kind":"text","probes":1,"profile":"aggregateFieldsProperty"}],
  ["test/built-ins/AggregateError/message-undefined-no-prop.js",{"sha256":"b0b8eec0d6b2ec8916972b3d422b5c3c86a3587eeabf6b38383d8775e891b947","kind":"absent","probes":2,"profile":"aggregateFields"}],
  ["test/built-ins/AggregateError/prototype/errors-absent-on-prototype.js",{"sha256":"9cc34f502de42b5fe8e5ef2a46703c0fdb45bc6ed92c8a8855a9aa8f26afc163","kind":"errors","probes":1,"profile":"aggregateFields"}],
  ["test/built-ins/AggregateError/prototype/message.js",{"sha256":"952f555b4bc3a2f096cfd3807b95f6cd6940d90a971c8101e29c1f8c0d6ecc32","kind":"message","probes":1,"profile":"aggregateFieldsProperty"}],
  ["test/built-ins/AggregateError/prototype/name.js",{"sha256":"2aac7c149c2f9981e1bf761988f3febbe7836cab85decb6114c577d8fac001ec","kind":"name","probes":1,"profile":"aggregateFieldsProperty"}],
]);

const mode = {flags:[],modes:["sloppy","strict"]};
const main = pinned(cases,new Map([["aggregateFields",mode]]));
const property = pinned(cases,new Map([
  ["aggregateFieldsProperty",{ ...mode, includes:["propertyHelper.js"] }],
]),new Map([...scripts,["propertyHelper.js","e2c648048dd2e51b393f1a65391d7348e148ac3646b38f34ae169790f513692e"]]));
function gate(profile) {
  return profile === "aggregateFieldsProperty" ? property : main;
}
export function verifyEval(row,profile,harness) {
  return gate(profile).verifyEval(row,profile,harness);
}
export function requireSource(row,spec,source) {
  gate(spec.profile).requireSource(row,spec,source);
}


const data = value => ({value,writable:true,enumerable:false,configurable:true});
const messages = {
  mixed:["42","false","true","string","null"],
  text:["42"],message:[""],name:["AggregateError"]
};

function checkedInstance(x,proto,arrayProto,seen,path) {
  assert.equal(Object.getPrototypeOf(x),proto,path);
  assert.ok(!Object.hasOwn(x,"cause"),path);
  const errors = Object.getOwnPropertyDescriptor(x,"errors");
  assert.ok(errors && Array.isArray(errors.value),path);
  assert.deepEqual(errors,data(errors.value),path);
  assert.equal(Object.getPrototypeOf(errors.value),arrayProto,path);
  assert.equal(errors.value.length,0,path);
  assert.ok(!seen.has(x) && !seen.has(errors.value),path);
  seen.add(x);
  seen.add(errors.value);
  return errors.value;
}

function traceCalls(row,mode,spec,source) {
  const {path} = row;
  gate(spec.profile).trace(row,mode,spec,source,ctx => {
    const E = ctx.AggregateError, proto = E.prototype, arrayProto = ctx.Array.prototype;
    const args = {
      mixed:[[42],[false],[true],["method"],[null]],
      text:[["42"]],absent:[[undefined],[]]
    }[spec.kind];
    const seen = new Set(), instances = [], log = [];
    ctx.AggregateError = new Proxy(E,{
      construct(fn,actual,newTarget) {
        const i = instances.length, input = actual[0];
        assert.equal(newTarget,ctx.AggregateError,path);
        assert.ok(i < args.length,path);
        assert.equal(actual.length,args[i].length + 1,path);
        assert.ok(Array.isArray(input) && !seen.has(input),path);
        assert.equal(input.length,0,path);
        assert.equal(Object.getPrototypeOf(input),arrayProto,path);
        seen.add(input);
        log.push("start");
        if (args[i][0] === "method") {
          const obj = actual[1], method = obj.toString;
          assert.ok(Object.hasOwn(obj,"toString"),path);
          obj.toString = new Proxy(method,{
            apply(f,self,values) {
              assert.equal(self,obj,path);
              assert.equal(values.length,0,path);
              const result = Reflect.apply(f,self,values);
              assert.equal(result,"string",path);
              log.push("convert");
              return result;
            }
          });
        } else if (args[i].length) {
          assert.equal(actual[1],args[i][0],path);
        }
        const x = Reflect.construct(fn,actual,newTarget);
        checkedInstance(x,proto,arrayProto,seen,path);
        assert.equal(input.length,0,path);
        const message = Object.getOwnPropertyDescriptor(x,"message");
        const expected = messages[spec.kind]?.[i];
        assert.deepEqual(message,expected === undefined ? undefined : data(expected),path);
        log.push("finish");
        instances.push(x);
        return x;
      }
    });
    return out => {
      assert.equal(out,spec.kind === "absent" ? undefined : true,path);
      assert.deepEqual(log,args.flatMap(a => a[0] === "method" ?
        ["start","convert","finish"] : ["start","finish"]),path);
      assert.equal(instances.length,args.length,path);
      for (let i=0;i<instances.length;i++) {
        assert.equal(ctx[spec.kind === "text" ? "obj" : "case"+(i+1)],instances[i],path);
        assert.ok(!Object.hasOwn(instances[i],"message"),path);
      }
    };
  });
}

function monitor(ctx,row,mode,spec,source) {
  requireSource(row,spec,source);
  const {path} = row, proto = ctx.AggregateError.prototype, arrayProto = ctx.Array.prototype;
  const propertyCase = spec.profile === "aggregateFieldsProperty";
  const finish = noFailure(ctx,path), seen = new Set(), inspected = [];
  assert.ok(!Object.hasOwn(proto,"errors"),path);
  const isProto = ["errors","message","name"].includes(spec.kind);
  let done = () => {};
  if (propertyCase) {
    ctx.verifyProperty = new Proxy(ctx.verifyProperty,{
      apply(fn,self,args) {
        const i = inspected.length;
        assert.ok(i < spec.probes,path);
        assert.equal(args.length,3,path);
        const [obj,key,expected] = args;
        if (isProto) assert.equal(obj,proto,path);
        else checkedInstance(obj,proto,arrayProto,seen,path);
        assert.equal(key,spec.kind === "name" ? "name" : "message",path);
        const actual = Object.getOwnPropertyDescriptor(obj,key);
        assert.deepEqual(actual,data(messages[spec.kind][i]),path);
        assert.deepEqual({...expected},actual,path);
        const result = Reflect.apply(fn,self,args);
        assert.equal(result,true,path);
        assert.ok(!Object.hasOwn(obj,key),path);
        inspected.push(obj);
        return result;
      }
    });
  } else {
    done = sameChecks(ctx,path,isProto ? [[false,false]] :
      [[false,false,"explicit"],[false,false,"implicit"]]);
  }
  return out => {
    finish();
    done();
    assert.equal(out,propertyCase ? true : undefined,path);
    if (propertyCase) assert.equal(inspected.length,spec.probes,path);
    if (!isProto) {
      for (let i=0;i<spec.probes;i++) {
        const x = ctx[spec.kind === "text" ? "obj" : "case"+(i+1)];
        if (propertyCase) assert.equal(inspected[i],x,path);
        else checkedInstance(x,proto,arrayProto,seen,path);
        assert.ok(!Object.hasOwn(x,"message"),path);
      }
      traceCalls(row,mode,spec,source);
    }
  };
}

export const aggregateFields = makeObserver(select(cases,"aggregateFields"),monitor);
export const aggregateFieldsProperty = makeObserver(select(cases,"aggregateFieldsProperty"),monitor);
