import assert from "node:assert/strict";
import { Script } from "node:vm";
import { makeObserver, noFailure, sameChecks, bindings } from "./try-flow.mjs";
import { select } from "./function-checked.mjs";

const cases = new Map([
  ["test/language/identifier-resolution/S10.2.2_A1_T1.js",{"sha256":"b3913bbafb6ef92e8a8da71e02b321744c2cdc53670d128442b172e83aec726d","kind":"before","probes":1,"profile":"identifierWalk"}],
  ["test/language/identifier-resolution/S10.2.2_A1_T2.js",{"sha256":"e7c74c2d8606e02b5c91da53d4325e44a886b09e7a8e59898d2212bdd801f15c","kind":"absent","probes":1,"profile":"identifierWalk"}],
  ["test/language/identifier-resolution/S10.2.2_A1_T3.js",{"sha256":"c3db8ac2209e2db0ca91e7b81b033eab4c58a755ff87c27be8e697145f1a5ffa","kind":"dead","probes":1,"profile":"identifierWalk"}],
  ["test/language/identifier-resolution/S10.2.2_A1_T4.js",{"sha256":"fef04763bb6bf4c3731962af9859f6d63d7937a1683bf31de751e65d3c991ca2","kind":"after","probes":1,"profile":"identifierWalk"}],
  ["test/language/identifier-resolution/S10.2.2_A1_T5.js",{"sha256":"53a6b5c1ad895b6601b62b89d9f363e56018563545cbadb7776d7135d7670662","kind":"before","probes":1,"profile":"identifierWalkSloppy"}],
  ["test/language/identifier-resolution/S10.2.2_A1_T6.js",{"sha256":"b422d798b3e756388372f1b56830361a850c5f336e50f8cbe84a108bdb71c818","kind":"absent","probes":1,"profile":"identifierWalkSloppy"}],
  ["test/language/identifier-resolution/S10.2.2_A1_T7.js",{"sha256":"99afd22e585a39d6bbb96b9be22c06a0e9b9c925916c3f7e77e461d72eb5ac1a","kind":"dead","probes":1,"profile":"identifierWalkSloppy"}],
  ["test/language/identifier-resolution/S10.2.2_A1_T8.js",{"sha256":"68a79d4a22efb961e3557b9f0e09db35303e5c11327effb975481bbdb8d47882","kind":"after","probes":1,"profile":"identifierWalkSloppy"}],
  ["test/language/identifier-resolution/S10.2.2_A1_T9.js",{"sha256":"092727e5fc91f9c58b3b5c274935f1992ef087729c3a0bab4e38fecb991bab4b","kind":"direct","probes":1,"profile":"identifierWalkSloppy"}],
  ["test/language/identifier-resolution/unscopables.js",{"sha256":"b7975b1214696e975860d74cfa5dc0d1c9e1248d453d84be00e40ecb64bd3a6a","kind":"mark","probes":1,"profile":"identifierWalk"}],
]);


function monitor(ctx,{path},mode,{kind,profile}) {
  const scoped = profile === "identifierWalkSloppy";
  if (scoped) assert.equal(mode,"sloppy",path);
  const proto = ctx.Object.prototype;
  const fun = ctx.Function.prototype;
  const mask = ctx.Symbol.unscopables;
  const before = new Set(Reflect.ownKeys(ctx));
  const names = ["x","f1","f2","myObj"];
  for (const k of [...names,mask]) assert.equal(k in ctx,false,path);
  const noError = noFailure(ctx,path);
  const compare = sameChecks(ctx,path,kind === "mark" ? [[86,86]] : []);
  const check = new Script("f1()");
  function object(obj,value) {
    assert.equal(Object.getPrototypeOf(obj),proto,path);
    assert.deepEqual(Reflect.ownKeys(obj),["x"],path);
    assert.deepEqual(Object.getOwnPropertyDescriptor(obj,"x"),
      {writable:true,enumerable:true,configurable:true,value},path);
    assert.equal(mask in obj,false,path);
  }
  return result => {
    assert.equal(result,undefined,path);
    if (kind === "mark") {
      bindings(ctx,path,names,new Map([["x",86]]));
      const d = Object.getOwnPropertyDescriptor(ctx,mask);
      assert.deepEqual(d,{writable:true,enumerable:true,configurable:true,value:ctx[mask]},path);
      object(ctx[mask],true);
    } else {
      const declared = new Map([["x",0],["f1",ctx.f1]]);
      if (scoped) {
        object(ctx.myObj,"obj");
        declared.set("myObj",ctx.myObj);
      }
      assert.equal(typeof ctx.f1,"function",path);
      assert.equal(Object.getPrototypeOf(ctx.f1),fun,path);
      assert.equal(ctx.f1.name,"f1",path);
      assert.equal(ctx.f1.length,0,path);
      assert.equal(mask in ctx,false,path);
      bindings(ctx,path,names,declared);
      // Inspect a fresh invocation after the original Script completed.
      const expected = scoped ? "obj" : kind === "absent" ? 0 : kind === "dead" ? undefined : 1;
      assert.equal(check.runInContext(ctx,{timeout:1000}),expected,path);
      bindings(ctx,path,names,declared);
    }
    assert.equal(Reflect.ownKeys(ctx).filter(k=>!before.has(k)).length,scoped ? 3 : 2,path);
    noError();
    compare();
  };
}

export const identifierWalk = makeObserver(select(cases,"identifierWalk"),monitor);
export const identifierWalkSloppy = makeObserver(select(cases,"identifierWalkSloppy"),monitor);
