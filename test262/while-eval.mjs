import assert from "node:assert/strict";
import { Script } from "node:vm";

import { sha256 } from "./inventory.mjs";
import { scriptContext } from "./realm.mjs";

const cases = new Map([
  ["test/language/statements/do-while/S12.6.1_A3.js",{"sha256":"e23804c6df0d6594a524123c65cf799a297b40acf71abc5a36229836ab476418","kind":"assign","probes":2,"order":"post"}],
  ["test/language/statements/while/S12.6.2_A3.js",{"sha256":"abcce5471fbea4f44bc00cfe8f1680fd8a104144b1c2b6b80e36c1cdb2855b6d","kind":"assign","probes":2,"order":"pre"}],
  ["test/language/statements/do-while/S12.6.1_A5.js",{"sha256":"d34a8c38396e06a9d0aed59c436e99478b4376f8fba236356cb6f2a120339052","kind":"jump","probes":3,"order":"post"}],
  ["test/language/statements/while/S12.6.2_A5.js",{"sha256":"f0f657b9a9a8eca76aa58e71f92cbb680b00a94b5c0a1aca073ced8459cc966c","kind":"jump","probes":3,"order":"pre"}],
  ["test/language/statements/do-while/S12.6.1_A7.js",{"sha256":"2ab0333dc6f0d4d019a1ff7038a902f45a4fdb6a77e958fc33a62952d96abd77","kind":"direct","probes":2,"order":"post"}],
  ["test/language/statements/while/S12.6.2_A7.js",{"sha256":"ee938b98371cacd4e07a6606e5ff8118fd6d3e419d162cc4a6792aa2be90ac2b","kind":"direct","probes":2,"order":"pre"}],
  ["test/language/statements/do-while/S12.6.1_A8.js",{"sha256":"a27c30e78884600a30e0577caa65bc70953c8263a96f58de2762a0dafd19f0ec","kind":"split","probes":2,"order":"post"}],
  ["test/language/statements/while/S12.6.2_A8.js",{"sha256":"b2cc631dd15362a4cb70376c7cb5fdd9748e2973e5859158a78010fdcd48a409","kind":"split","probes":2,"order":"pre"}],
]);

export const observer = {
  paths: [...cases.keys()],
  get: path => cases.get(path),
  monitor: monitorWhileEval,
};

export function permitsEval(row) {
  return cases.has(row.path) && cases.get(row.path).sha256 === row.sha256;
}

const resultName = "__evaluated";
const simple = "__in__do";
const first = "__in__do__before__break";
const dead = "__in__do__after__break";
const counter = "__condition";
const odds = "__odds";
const all = [resultName,simple,first,dead,counter,odds];

function pattern(spec) {
  const events = [], final = new Map([[resultName,undefined]]);
  const set = (name,value) => {
    events.push(["set",name,value]);
    final.set(name,value);
  };
  const get = name => events.push(["get",name,final.get(name)]);
  const pre = spec.order === "pre";
  if (spec.kind === "assign") {
    final.set(simple,undefined);
    if (!pre) set(simple,1);
    set(resultName,pre ? undefined : 1);
    get(simple);
  } else if (spec.kind === "jump") {
    final.set(dead,undefined);
    set(first,1);
    set(resultName,1);
    get(first);
    get(dead);
  } else {
    const split = spec.kind === "split";
    set(counter,0);
    if (split) set(odds,0);
    if (pre) get(counter);
    for (let n=1;n<=(split ? 10 : 5);n++) {
      get(counter);
      set(counter,n);
      if (split) {
        get(counter);
        events.push(["split",String(n/2),n]);
        if (n%2 === 0) {
          get(odds);
          set(odds,n/2);
        }
      }
      get(counter);
    }
    set(resultName,4);
    get(split ? odds : counter);
  }
  get(resultName);
  return { events,final };
}

function trace(row,mode,spec,source,events,names) {
  const { path } = row;
  assert.ok(permitsEval(row),path);
  assert.equal(sha256(source),spec.sha256,path);
  const ctx = scriptContext({ codeGeneration:{ strings:permitsEval(row),wasm:false } });
  new Script("class Test262Error extends Error {}").runInContext(ctx,{ timeout:1000 });
  let seen = 0;
  function expect(op,key) {
    assert.ok(seen < events.length,path);
    const [action,name,value] = events[seen++];
    assert.equal(action,op,path);
    assert.equal(name,key,path);
    return value;
  }
  for (const key of names) {
    let current;
    Object.defineProperty(ctx,key,{
      enumerable:true,configurable:true,
      get() {
        assert.equal(current,expect("get",key),path);
        return current;
      },
      set(next) {
        assert.equal(next,expect("set",key),path);
        current = next;
      }
    });
  }
  if (spec.kind === "split") {
    const proto = new Script("String.prototype").runInContext(ctx,{ timeout:1000 });
    proto.split = new Proxy(proto.split,{
      apply(fn,receiver,args) {
        const n = expect("split",receiver);
        assert.equal(args.length,1,path);
        assert.equal(args[0],".",path);
        const result = Reflect.apply(fn,receiver,args);
        assert.equal(result.length,n%2 ? 2 : 1,path);
        assert.equal(result[0],String(Math.floor(n/2)),path);
        if (n%2) assert.equal(result[1],"5",path);
        return result;
      }
    });
  }
  const code = (mode === "strict" ? '"use strict";\n' : "") + source;
  const result = new Script(code,{ filename:path }).runInContext(ctx,{ timeout:1000 });
  assert.equal(result,undefined,path);
  assert.equal(seen,events.length,path);
}

function monitorWhileEval(ctx,row,mode,spec,source) {
  const { path } = row;
  assert.equal(cases.get(path),spec,path);
  assert.ok(mode === "sloppy" || mode === "strict",path);
  assert.ok(permitsEval(row),path);
  assert.equal(sha256(source),spec.sha256,path);
  const { events,final } = pattern(spec);
  for (const name of all) assert.equal(name in ctx,false,path);
  assert.equal(events.slice(-spec.probes).filter(([op]) => op === "get").length,spec.probes,path);
  return result => {
    assert.equal(result,undefined,path);
    for (const name of all) {
      const d = Object.getOwnPropertyDescriptor(ctx,name);
      assert.equal(Boolean(d),final.has(name),path);
      if (d) {
        assert.equal(d.writable,true,path);
        assert.equal(d.enumerable,true,path);
        assert.equal(d.configurable,false,path);
        assert.equal(d.value,final.get(name),path);
      }
    }
    trace(row,mode,spec,source,events,final.keys());
  };
}
