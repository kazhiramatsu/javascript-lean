import assert from "node:assert/strict";
import { Script } from "node:vm";
import { expectData } from "./annex-eval-common.mjs";
import { makeObserver,noFailure } from "./try-flow.mjs";
import { sha256 } from "./inventory.mjs";
import { scriptContext } from "./realm.mjs";

const cases = new Map([
  ["test/language/computed-property-names/object/accessor/getter-super.js",{sha256:"d18f6f75d6447f4f8cf4c75809ad307d64c01bff2b61877d536c9a821cabcabd",profile:"computedHome",kind:"getter",probes:4}],
  ["test/language/computed-property-names/object/accessor/setter-super.js",{sha256:"bdb9d07ce28efe7dac69b9ec17522201d26f650c564a5f1b397f53eab5ec48fa",profile:"computedHome",kind:"setter",probes:4}],
  ["test/language/computed-property-names/object/method/super.js",{sha256:"aa86f2fc213862a8c58a48eef0708300acee8ea48d0b03881e12b8d908f02e63",profile:"computedHome",kind:"method",probes:4}],
]);

const names = ["a","b","0","1"];
function expected(kind,i) {
  return names[i]+(kind === "setter" ? " "+String(i+2) : " proto m");
}

// Supplementary call instrumentation uses an isolated realm. It cannot
// replace the real harness run, whose original descriptors remain intact.
function trace(raw,path,mode,spec) {
  assert.equal(cases.get(path),spec,path);
  assert.equal(sha256(raw),spec.sha256,path);
  const ctx = scriptContext({codeGeneration:{strings:false,wasm:false}});
  const setter = spec.kind === "setter";
  let changes = 0, calls = 0, observations = 0;
  const native = ctx.Object.setPrototypeOf;
  ctx.Object.setPrototypeOf = new Proxy(native,{
    apply(fn,self,args) {
      assert.equal(++changes,1,path);
      assert.equal(args.length,2,path);
      const [obj,proto] = args;
      assert.equal(obj,ctx.object,path);
      assert.equal(proto,ctx.proto,path);
      assert.equal(Object.getPrototypeOf(obj),ctx.Object.prototype,path);
      const result = Reflect.apply(fn,self,args);
      assert.equal(result,obj,path);
      assert.equal(Object.getPrototypeOf(obj),proto,path);
      const original = Object.getOwnPropertyDescriptor(proto,"m");
      Object.defineProperty(proto,"m",{...original,value:new Proxy(original.value,{
        apply(target,receiver,values) {
          const i = calls++;
          assert.equal(i,observations,path);
          assert.ok(i<spec.probes,path);
          assert.equal(receiver,obj,path);
          assert.equal(values.length,setter ? 2 : 0,path);
          if (setter) {
            assert.equal(values[0],names[i],path);
            assert.equal(values[1],i+2,path);
            assert.equal(ctx.value,i === 0 ? undefined : expected(spec.kind,i-1),path);
          }
          const output = Reflect.apply(target,receiver,values);
          assert.equal(output,setter ? undefined : " proto m",path);
          if (setter) assert.equal(ctx.value,expected(spec.kind,i),path);
          return output;
        }
      })});
      return result;
    }
  });
  ctx.assert = Object.freeze({sameValue(a,b) {
    const i = observations++;
    assert.equal(calls,i+1,path);
    assert.equal(a,expected(spec.kind,i),path);
    assert.equal(b,a,path);
  }});
  const body = (mode === "strict" ? '"use strict";\n' : "")+raw;
  assert.equal(new Script(body,{filename:path}).runInContext(ctx,{timeout:1000}),undefined,path);
  assert.equal(changes,1,path);
  assert.equal(calls,spec.probes,path);
  assert.equal(observations,spec.probes,path);
}

function install(ctx,row,mode,spec,source) {
  const {path} = row;
  const {kind,probes} = spec;
  const clean = noFailure(ctx,path);
  const fnProto = ctx.Function.prototype;
  const objProto = ctx.Object.prototype;
  let seen = 0;
  ctx.assert.sameValue = new Proxy(ctx.assert.sameValue,{
    apply(fn,self,args) {
      const i = seen++;
      assert.ok(i<probes,path);
      assert.equal(args.length,3,path);
      assert.equal(args[0],expected(kind,i),path);
      assert.equal(args[1],args[0],path);
      assert.equal(typeof args[2],"string",path);
      if (kind === "setter") assert.equal(ctx.value,args[0],path);
      const value = Reflect.apply(fn,self,args);
      assert.equal(value,undefined,path);
      return value;
    }
  });
  return result => {
    clean();
    assert.equal(result,undefined,path);
    assert.equal(seen,probes,path);
    assert.equal(Object.getPrototypeOf(ctx.object),ctx.proto,path);
    assert.equal(Object.getPrototypeOf(ctx.proto),objProto,path);
    const m = Object.getOwnPropertyDescriptor(ctx.proto,"m").value;
    expectData(path,ctx.proto,"m",m,true,true,true);
    assert.equal(Object.getPrototypeOf(m),fnProto,path);
    assert.equal(m.length,kind === "setter" ? 2 : 0,path);
    assert.equal(Reflect.ownKeys(ctx.object).length,probes,path);
    for (const key of names) {
      const d = Object.getOwnPropertyDescriptor(ctx.object,key);
      assert.equal(d.enumerable,true,path);
      assert.equal(d.configurable,true,path);
      if (kind === "method") expectData(path,ctx.object,key,d.value,true,true,true);
      if (kind === "getter") assert.equal(d.set,undefined,path);
      if (kind === "setter") assert.equal(d.get,undefined,path);
      const active = kind === "method" ? d.value : kind === "setter" ? d.set : d.get;
      assert.equal(Object.getPrototypeOf(active),fnProto,path);
      assert.equal(active.length,kind === "setter" ? 1 : 0,path);
    }
    trace(source,path,mode,spec);
  };
}

export const computedHome = makeObserver(cases,install);
