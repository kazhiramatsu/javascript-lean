import assert from "node:assert/strict";
import { types } from "node:util";
import { Script } from "node:vm";
import { sha256 } from "./inventory.mjs";

const cases = new Map([
  ["test/language/expressions/async-arrow-function/arrow-returns-promise.js",{"sha256":"f4fbfc77977bfcfd30247cd127ccbb3f46d432c396f86546d07159cce8f298e8","kind":"addition","probes":2,"profile":"asyncSum"}],
]);

export function asyncSumMetadata(row,profile,source) {
  if (profile !== "asyncSum") return null;
  const {path} = row;
  const spec = cases.get(path);
  assert.ok(spec,path);
  assert.equal(row.phase,"positive",path);
  assert.equal(row.type,null,path);
  assert.equal(row.sha256,spec.sha256,path);
  assert.equal(sha256(source),spec.sha256,path);
  assert.deepEqual(row.modes,["sloppy","strict"],path);
  assert.deepEqual(row.flags,["async"],path);
  assert.deepEqual(row.includes,[],path);
  assert.deepEqual(row.harness,["assert.js","sta.js","doneprintHandle.js"],path);
  return spec;
}

// Only used for the second drain. Each marker is created in the Script
// realm so its promise jobs share the context's explicit FIFO checkpoint.
// Schedule the first marker at getPrototypeOf, after the first suspension.
const prepare = new Script(`
  (() => {
    const seed = Promise.resolve();
    const then = Promise.prototype.then;
    const apply = Reflect.apply;
    return {O:Object,P:Promise,enqueue(note){
      let index = 0;
      function mark(){
        note(++index);
        if (index < 3) apply(then,seed,[mark]);
      }
      apply(then,seed,[mark]);
    }};
  })()
`,{filename:"inspect-async-sum.js"});

export function monitorAsyncSum(ctx,path) {
  assert.ok(cases.has(path),path);
  const {O,P,enqueue} = prepare.runInContext(ctx,{timeout:1000});
  const events = [];
  const snapshots = [];
  let outer, derived;
  let done = 0;
  function trap(obj,k,apply) {
    obj[k] = new Proxy(obj[k],{apply});
  }
  function native(p) {
    assert.ok(types.isPromise(p),path);
    assert.equal(Object.getPrototypeOf(p),P.prototype,path);
    assert.equal(Object.hasOwn(p,"then"),false,path);
  }
  trap(O,"getPrototypeOf",(fn,receiver,args)=>{
    assert.equal(receiver,O,path);
    assert.equal(args.length,1,path);
    assert.equal(args[0],ctx.p,path);
    assert.equal(outer,undefined,path);
    outer = ctx.p;
    native(outer);
    const result = Reflect.apply(fn,receiver,args);
    assert.equal(result,P.prototype,path);
    events.push("prototype");
    enqueue(index=>{
      events.push("marker"+index);
      snapshots.push(done);
    });
    return result;
  });
  trap(ctx.assert,"sameValue",(fn,receiver,args)=>{
    assert.equal(receiver,ctx.assert,path);
    assert.equal(args.length,2,path);
    assert.equal(args[0],3,path);
    assert.equal(args[1],3,path);
    events.push("sum");
    return Reflect.apply(fn,receiver,args);
  });
  trap(ctx,"assert",(fn,receiver,args)=>{
    assert.equal(args.length,1,path);
    assert.equal(args[0],true,path);
    events.push("assert");
    return Reflect.apply(fn,receiver,args);
  });
  trap(ctx,"$DONE",(fn,receiver,args)=>{
    assert.equal(args.length,0,path);
    done++;
    events.push("done");
    return Reflect.apply(fn,receiver,args);
  });
  trap(P.prototype,"then",(fn,receiver,args)=>{
    assert.equal(receiver,outer,path);
    assert.equal(args.length,2,path);
    assert.equal(typeof args[0],"function",path);
    assert.equal(args[0].length,1,path);
    assert.equal(args[1],ctx.$DONE,path);
    assert.notEqual(args[0],args[1],path);
    assert.equal(derived,undefined,path);
    // Keep both reactions intact, including their original realms.
    derived = Reflect.apply(fn,receiver,args);
    native(derived);
    assert.notEqual(derived,outer,path);
    events.push("then");
    return derived;
  });
  return result=>{
    assert.equal(result,derived,path);
    assert.equal(ctx.p,outer,path);
    native(outer);
    native(derived);
    assert.deepEqual(events,["prototype","assert","then","marker1","marker2","sum","done","marker3"],path);
    assert.deepEqual(snapshots,[0,0,1],path);
    assert.equal(done,1,path);
  };
}
