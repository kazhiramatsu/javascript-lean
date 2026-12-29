import assert from "node:assert/strict";
import { noFailure, makeObserver } from "./try-flow.mjs";
import { pinned } from "./function-checked.mjs";
import { expectData } from "./annex-eval-common.mjs";

const cases = new Map([
  ["test/language/types/reference/S8.7_A2.js",{"sha256":"e61e0a16698cfcd7989e59e128dc6793bbe61419bd0897fdb69f052ffa795721","profile":"referenceAliases","kind":"mutate","probes":0}],
  ["test/language/types/reference/S8.7_A3.js",{"sha256":"ef502bfbb5b1ad246f1c724ebee1e261e8a40f719f07911fec895c4dee27a5de","profile":"referenceAliases","kind":"replace","probes":0}],
  ["test/language/types/reference/S8.7_A4.js",{"sha256":"56d643f8f98ecbe2de16cc7eed0d4fb42755fed70c7f8161d2ebb75d4e03e70d","profile":"referenceAliases","kind":"append","probes":0}],
]);

const profiles = new Map([["referenceAliases",{flags:[],modes:["sloppy","strict"]}]]);
export const {verifyEval, requireSource, trace} = pinned(cases,profiles);

function array(path,x,proto,items) {
  assert.ok(Array.isArray(x),path);
  assert.equal(Object.getPrototypeOf(x),proto,path);
  expectData(path,x,"length",items.length,true,false,false);
  for (let i=0;i<items.length;i++) expectData(path,x,String(i),items[i],true,true,true);
}

function install(ctx,path,kind,events) {
  const clear = noFailure(ctx,path);
  const arr = ctx.Array.prototype;
  const str = ctx.String.prototype;
  const primitive = str.valueOf;
  if (events) {
    const obj = kind === "append" ? str : arr;
    const slot = kind === "append" ? "valueOf" : "push";
    obj[slot] = new Proxy(obj[slot],{
      apply(fn,self,args) {
        const result = Reflect.apply(fn,self,args);
        events.push({self,args:[...args],result});
        return result;
      }
    });
  }
  return result => {
    clear();
    assert.equal(result,undefined,path);
    function global(name) {
      expectData(path,ctx,name,ctx[name],true,true,false);
      return ctx[name];
    }
    if (kind === "append") {
      const ref = global("itemRef");
      assert.equal(global("item"),"testing",path);
      assert.equal(Object.getPrototypeOf(ref),str,path);
      assert.equal(Reflect.apply(primitive,ref,[]),"test",path);
      expectData(path,ref,"length",4,false,false,false);
      for (let i=0;i<4;i++) expectData(path,ref,String(i),"test"[i],false,true,false);
      if (events) {
        assert.equal(events.length,2,path);
        for (const event of events) {
          assert.equal(event.self,ref,path);
          assert.equal(event.args.length,0,path);
          assert.equal(event.result,"test",path);
        }
      }
      return;
    }
    const items = global("items");
    const old = global("itemsRef");
    if (kind === "replace") {
      assert.notEqual(items,old,path);
      array(path,items,arr,["new","array"]);
      array(path,old,arr,["one","two","three"]);
      return;
    }
    assert.equal(kind,"mutate",path);
    assert.equal(items,old,path);
    array(path,items,arr,["one","duo","three"]);
    if (events) {
      assert.equal(events.length,1,path);
      const event = events[0];
      assert.notEqual(event.self,items,path);
      assert.equal(event.args.length,1,path);
      assert.equal(event.args[0],"four",path);
      assert.equal(event.result,4,path);
      array(path,event.self,arr,["one","two","three","four"]);
    }
  };
}

function monitor(ctx,row,mode,spec,source) {
  requireSource(row,spec,source);
  const finish = install(ctx,row.path,spec.kind,null);
  return result => {
    finish(result);
    if (spec.kind !== "replace")
      trace(row,mode,spec,source,t => install(t,row.path,spec.kind,[]));
  };
}
export const referenceAliases = makeObserver(cases,monitor);
