import assert from "node:assert/strict";
import { makeObserver, noFailure, sameChecks } from "./try-flow.mjs";
import { pinned, scripts } from "./function-checked.mjs";
import { nestedScripts } from "./global-script-host.mjs";

const cases = new Map([
  ["test/language/global-code/decl-func.js",{"sha256":"4c134bf3c45ab177e58d01286c9c8555af99e9a703419a7426194d17595f2f5c","kind":"function","probes":2,"profile":"globalHelper"}],
  ["test/language/global-code/decl-var.js",{"sha256":"749a2e27a89640f3824703d24451e2f9b9eaca1bb1b7b5f5e04527250c8bcf46","kind":"var","probes":1,"profile":"globalHelper"}],
  ["test/language/global-code/script-decl-func.js",{"sha256":"7d618dee98fc04c52c30607dd626afa7faf34501bb19dc59bca6b52f76d3bb93","kind":"function","probes":6,"profile":"globalHelper","nested":true}],
  ["test/language/global-code/script-decl-var.js",{"sha256":"19af374aa2596b892fa98d4c2a0fceb162947a0feca40eb9000d365ea67e67b8","kind":"var","probes":3,"profile":"globalHelper","nested":true}],
]);

const helpers = new Map([...scripts,
  ["propertyHelper.js","e2c648048dd2e51b393f1a65391d7348e148ac3646b38f34ae169790f513692e"]
]);
const profiles = new Map([["globalHelper",{
  flags:[],modes:["sloppy","strict"],includes:["propertyHelper.js"]
}]]);
export const {verifyEval,requireSource} = pinned(cases,profiles,helpers);
const names = ["brandNew","configurable","nonConfigurable"];
const messages = [
  "new binding on an extensible global object",
  "like-named configurable property",
  "like-named non-configurable data property that is writable and enumerable"
];
const phases = ["isEnumerable","isWritable","isConfigurable"];

function monitor(ctx,row,mode,spec,source) {
  const {path} = row;
  requireSource(row,spec,source);
  const root = ctx.globalThis, prototype = ctx.Object.prototype, fnProto = ctx.Function.prototype;
  const count = spec.nested ? 3 : 1;
  const fn = spec.kind === "function";
  const noError = noFailure(ctx,path);
  const keys = names.slice(0,count);
  const own = k => Object.getOwnPropertyDescriptor(root,k);
  const missing = k => assert.equal(k in root,false,path);
  for (const k of names) missing(k);
  const expected = keys.flatMap((_,i) => {
    const descriptor = ["object","object","The desc argument should be an object or undefined, [object Object]"];
    return fn ? [["function","function",messages[i]],descriptor] : [descriptor];
  });
  const comparisons = sameChecks(ctx,path,expected);
  const published = [];
  function attributes(i) {
    const both = i === 0 || fn;
    const flags = {writable:both,enumerable:both,configurable:!fn && i===1};
    return fn ? flags : {value:i === 0 ? undefined : 0,...flags};
  }
  function inspect(i,after = false) {
    const name = keys[i];
    if (!fn && after && i===1) return missing(name);
    const d = own(name);
    assert.ok(d,path);
    if (fn) {
      const f = d.value;
      assert.equal(typeof f,"function",path);
      assert.equal(Object.getPrototypeOf(f),fnProto,path);
      assert.equal(f.name,name,path);
      assert.equal(f.length,0,path);
      assert.equal(Object.getPrototypeOf(f.prototype),prototype,path);
      assert.equal(f.prototype.constructor,f,path);
      if (published[i]) assert.equal(published[i],f,path);
      else {
        assert.equal(published.includes(f),false,path);
        published[i] = f;
      }
    }
    assert.deepEqual(d,{value:d.value,...attributes(i)},path);
  }
  let checks = 0, phase;
  const calls = spec.nested ? keys.map((name,i) => ({
    text:fn ? "function "+name+"() {}" : "var "+name+";",
    before() {
      assert.equal(checks,i,path);
      assert.equal(Object.isExtensible(root),i===0,path);
      for (let j=0;j<i;j++) inspect(j,true);
      if (i===0) missing(name);
      else {
        const old = fn && i===2;
        assert.deepEqual(own(name),{value:0,writable:old,enumerable:old,configurable:i===1},path);
      }
    },
    after() { inspect(i); }
  })) : [];
  const complete = nestedScripts(ctx,path,calls);
  for (const [index,helper] of phases.entries()) {
    ctx[helper] = new Proxy(ctx[helper],{
      apply(target,self,args) {
        assert.equal(phase,index,path);
        const i = checks;
        assert.equal(args.length,index===2 ? 3 : 2,path);
        assert.equal(args[0],root,path);
        assert.equal(args[1],keys[i],path);
        inspect(i);
        if (index===2) assert.deepEqual({...args[2]},own(keys[i]),path);
        const answer = Reflect.apply(target,self,args);
        assert.equal(answer,attributes(i)[["enumerable","writable","configurable"][index]],path);
        inspect(i,index===2);
        phase++;
        return answer;
      }
    });
  }
  ctx.verifyProperty = new Proxy(ctx.verifyProperty,{
    apply(target,self,args) {
      assert.equal(phase,undefined,path);
      assert.ok(checks<count,path);
      assert.equal(args.length,3,path);
      const [obj,name,desc] = args;
      assert.equal(obj,root,path);
      assert.equal(name,keys[checks],path);
      assert.equal(Object.getPrototypeOf(desc),prototype,path);
      assert.deepEqual(Reflect.ownKeys(desc),Object.keys(attributes(checks)),path);
      assert.deepEqual({...desc},attributes(checks),path);
      inspect(checks);
      phase = 0;
      const answer = Reflect.apply(target,self,args);
      assert.equal(answer,true,path);
      assert.equal(phase,3,path);
      inspect(checks,true);
      checks++;
      phase = undefined;
      return answer;
    }
  });
  return result => {
    complete();
    comparisons();
    noError();
    assert.equal(checks,count,path);
    assert.equal(result,true,path);
    assert.equal(Object.isExtensible(root),!spec.nested,path);
    assert.equal(checks*(fn ? 2 : 1),spec.probes,path);
    for (let i=0;i<count;i++) inspect(i,true);
    for (const k of names.slice(count)) missing(k);
  };
}

export const globalHelper = makeObserver(cases,monitor);
