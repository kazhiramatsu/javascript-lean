import assert from "node:assert/strict";
import { Script } from "node:vm";

import { sha256 } from "./inventory.mjs";
import { scriptContext } from "./realm.mjs";

const cases = new Map([
  ["test/language/statements/do-while/S12.6.1_A4_T2.js",{"sha256":"11fe7f5b0bfbe1158d93445b07d965cd1a1a1cf88d87aa17c4033e72054c2f26","kind":"inner","probes":1,"order":"post"}],
  ["test/language/statements/while/S12.6.2_A4_T2.js",{"sha256":"de4b77282d2612097902a8135efb257fda3810ba13db405a456601b80ac1093d","kind":"inner","probes":1,"order":"pre"}],
  ["test/language/statements/do-while/S12.6.1_A4_T3.js",{"sha256":"dc653ec4893e90b7b5b1e510ca318fb3cef8ae9f93803f46c535a9ac5dbd95e2","kind":"outer","probes":1,"order":"post"}],
  ["test/language/statements/while/S12.6.2_A4_T3.js",{"sha256":"b44c123f821678d3430931d2fceb302c43b30110b7ee66a98761fba052e6446f","kind":"outer","probes":1,"order":"pre"}],
  ["test/language/statements/do-while/S12.6.1_A4_T4.js",{"sha256":"8edd184069401c455319b7044804366f33a52b6c18ea9dc11ef8d68132e024a8","kind":"nearest","probes":1,"order":"post"}],
  ["test/language/statements/while/S12.6.2_A4_T4.js",{"sha256":"47030a2e7cc2202e164ea6dde8fa89d3da490861e7360cc2ba7b2eedcf62f179","kind":"nearest","probes":1,"order":"pre"}],
  ["test/language/statements/do-while/S12.6.1_A4_T5.js",{"sha256":"1b1a3520a852167cbf7e179a4af5fd5dd011f5ebe3fe1f7c2d6a2b330e9e926a","kind":"block","probes":1,"order":"post"}],
  ["test/language/statements/while/S12.6.2_A4_T5.js",{"sha256":"37b0d7c0fa3167140b2139992ba0a0001517afd772369da68106b0e8dc0db993","kind":"block","probes":1,"order":"pre"}],
]);

export const observer = {
  paths: [...cases.keys()],
  get: path => cases.get(path),
  monitor: monitorWhileLabel,
};

const fields = ["__in__do__before__break","__in__do__IN__before__break",
  "__in__do__IN__after__break","__in__do__after__break"];

function pattern(spec) {
  const events = [];
  const write = (field,value) => events.push(["set",field,value]);
  const read = field => events.push(["get",field]);
  if (spec.kind === "block") {
    write("i",0);
    for (let k=1;k<=10;k++) {
      read("i");
      write("i",k);
      read("i");
    }
    read("i");
    return { events, names:["i"] };
  }
  const [a,b,,d] = fields;
  const values = spec.kind === "outer" ? ["once","in"] :
    spec.kind === "inner" ? ["black","hole","won't you come"] :
    spec.order === "pre" ? ["can't","get","Satisfaction"] : ["reached","reached","where am i"];
  if (spec.order === "pre") read(a);
  write(a,values[0]);
  write(b,values[1]);
  if (spec.kind !== "outer") {
    write(d,values[2]);
    if (spec.order === "pre") read(a);
  }
  for (const name of fields) read(name);
  return { events,names:fields };
}

function trace(source,mode,path,events,names) {
  const ctx = scriptContext({ codeGeneration:{ strings:false,wasm:false } });
  new Script(`
    class Test262Error extends Error {}
    const assert = { sameValue(a,b) { if (!Object.is(a,b)) throw new Test262Error(); } };
  `).runInContext(ctx,{ timeout:1000 });
  let seen = 0;
  function operation(action,name) {
    assert.ok(seen < events.length,path);
    const event = events[seen++];
    assert.equal(event[0],action,path);
    assert.equal(event[1],name,path);
    return event[2];
  }
  for (const name of names) {
    let value;
    Object.defineProperty(ctx,name,{
      enumerable:true,configurable:true,
      get() {
        operation("get",name);
        return value;
      },
      set(next) {
        assert.equal(next,operation("set",name),path);
        value = next;
      }
    });
  }
  const code = (mode === "strict" ? '"use strict";\n' : "") + source;
  const result = new Script(code,{ filename:path }).runInContext(ctx,{ timeout:1000 });
  assert.equal(result,undefined,path);
  assert.equal(seen,events.length,path);
}

function monitorWhileLabel(ctx,row,mode,spec,source) {
  const { path } = row;
  assert.equal(cases.get(path),spec,path);
  assert.ok(mode === "sloppy" || mode === "strict",path);
  assert.equal(row.sha256,spec.sha256,path);
  assert.equal(sha256(source),spec.sha256,path);
  const { events,names } = pattern(spec);
  const final = new Map(names.map(key => [key,undefined]));
  for (const [op,key,v] of events) if (op === "set") final.set(key,v);
  const all = [...fields,"i","do_in","do_out","woohoo"];
  for (const key of all) assert.equal(key in ctx,false,path);
  let probes = 0;
  ctx.assert.sameValue = new Proxy(ctx.assert.sameValue,{
    apply(fn,receiver,args) {
      assert.equal(spec.kind,"block",path);
      assert.equal(args.length,2,path);
      assert.equal(args[0],10,path);
      assert.equal(args[1],10,path);
      const result = Reflect.apply(fn,receiver,args);
      assert.equal(result,undefined,path);
      probes++;
      return result;
    }
  });
  return result => {
    assert.equal(result,undefined,path);
    assert.equal(probes,spec.kind === "block" ? spec.probes : 0,path);
    for (const key of all) {
      const descriptor = Object.getOwnPropertyDescriptor(ctx,key);
      assert.equal(Boolean(descriptor),final.has(key),path);
      if (descriptor) {
        assert.equal(descriptor.writable,true,path);
        assert.equal(descriptor.value,final.get(key),path);
      }
    }
    trace(source,mode,path,events,names);
  };
}
