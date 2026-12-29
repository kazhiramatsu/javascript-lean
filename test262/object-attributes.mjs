import assert from "node:assert/strict";
import { counters, noFailure, makeObserver } from "./try-flow.mjs";
import { pinned } from "./function-checked.mjs";
import { expectData } from "./annex-eval-common.mjs";

const cases = new Map([
  ["test/language/types/object/S8.6.1_A1.js",{"sha256":"2abcdc221f69346435ef28bd8fda0cb62fd090df668106254ced6a72b58f1919","profile":"objectAttributesSloppy","kind":"readonly","probes":0}],
  ["test/language/types/object/S8.6.1_A2.js",{"sha256":"55c1e03161e50259a337445644e5719fbb96b71dd615c65d0560b20f201a3de3","profile":"objectAttributes","kind":"hidden","probes":0}],
  ["test/language/types/object/S8.6.1_A3.js",{"sha256":"87401082680746b4b2e30b47e3eb4c5a528fde649cc3a5a5d3983de3d10ddd3b","profile":"objectAttributesSloppy","kind":"permanent","probes":0}],
  ["test/language/types/object/S8.6_A4_T1.js",{"sha256":"aaf808d11c2862aef3113d21fcc63d58d1ddadc5e46c4f8c9316f362ae4cbf37","profile":"objectAttributes","kind":"creation","probes":0}],
]);

const profiles = new Map([
  ["objectAttributes",{flags:[],modes:["sloppy","strict"]}],
  ["objectAttributesSloppy",{flags:["noStrict"],modes:["sloppy"]}],
]);
export const {verifyEval, requireSource, trace} = pinned(cases,profiles);

const fields = ["bar","some","foo"];

function counterFrame(ctx,path,empty) {
  const events = [];
  if (empty) events.push(["set","count",0],["get","count",0]);
  else for (let turn=0;turn<3;turn++) {
    events.push(["set","count",0]);
    for (let i=0;i<3;i++) {
      events.push(["set","property",fields[i]],["get","count",i],["set","count",i+1]);
    }
    events.push(["get","count",3]);
  }
  const finish = counters(ctx,path,empty ? ["count"] : ["count","property"],events);
  return value => {
    assert.equal(value,undefined,path);
    finish();
    if (empty) assert.equal(Reflect.has(ctx,"p"),false,path);
  };
}

function monitor(ctx,row,mode,spec,source) {
  requireSource(row,spec,source);
  const path = row.path;
  const clear = noFailure(ctx,path);
  const math = ctx.Math;
  const number = ctx.Number;
  const proto = ctx.Object.prototype;
  if (spec.kind === "readonly") expectData(path,math,"E",Math.E,false,false,false);
  if (spec.kind === "permanent") expectData(path,number,"NaN",NaN,false,false,false);
  if (spec.kind === "hidden") assert.equal(Reflect.has(ctx,"p"),false,path);
  return answer => {
    clear();
    assert.equal(answer,undefined,path);
    switch (spec.kind) {
      case "readonly":
        assert.equal(ctx.Math,math,path);
        expectData(path,math,"E",Math.E,false,false,false);
        expectData(path,ctx,"__e",Math.E,true,true,false);
        break;
      case "permanent":
        assert.equal(ctx.Number,number,path);
        expectData(path,number,"NaN",NaN,false,false,false);
        break;
      case "hidden":
        assert.equal(ctx.Number,number,path);
        assert.equal(Reflect.has(ctx,"p"),false,path);
        expectData(path,ctx,"count",0,true,true,false);
        trace(row,mode,spec,source,c => counterFrame(c,path,true));
        break;
      case "creation": {
        expectData(path,ctx,"count",3,true,true,false);
        expectData(path,ctx,"property","foo",true,true,false);
        const records = new Set();
        for (const name of ["obj","obj_","obj__"]) {
          const o = ctx[name];
          records.add(o);
          expectData(path,ctx,name,o,true,true,false);
          assert.equal(Object.getPrototypeOf(o),proto,path);
          assert.deepEqual(Reflect.ownKeys(o),fields,path);
          expectData(path,o,"bar",true,true,true,true);
          expectData(path,o,"some",1,true,true,true);
          expectData(path,o,"foo","a",true,true,true);
        }
        assert.equal(records.size,3,path);
        trace(row,mode,spec,source,c => counterFrame(c,path,false));
        break;
      }
      default: assert.fail(path);
    }
  };
}
function observer(profile) {
  return makeObserver(new Map([...cases].filter(([,entry]) => entry.profile === profile)),monitor);
}
export const objectAttributes = observer("objectAttributes");
export const objectAttributesSloppy = observer("objectAttributesSloppy");
