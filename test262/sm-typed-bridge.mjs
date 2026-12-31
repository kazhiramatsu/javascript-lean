import assert from "node:assert/strict";
import { Script } from "node:vm";
import { makeObserver } from "./try-flow.mjs";
import { typedSlots } from "./sm-typed-set.mjs";

const cases = new Map([
  ["test/staging/sm/TypedArray/sort_globals.js",{"sha256":"2dacdc1b9c5df636e7bdf6b4d3fcc678740a26aa7a20385021b7844a2fa433c6","kind":"foreign","probes":1,"profile":"smTypedBridge","hosts":1}],
]);

export const smTypedBridge = makeObserver(cases,(ctx,{path}) => {
  const local = ctx.Int32Array;
  const proto = Object.getPrototypeOf(local.prototype);
  const slots = typedSlots(ctx,path,local);
  const asc = [1,2,3], desc = [3,2,1];
  let view, expected, before, foreignBuffer, comparing = false, cursor = 0;
  proto.sort = new Proxy(proto.sort,{apply(fn,self,args) {
    assert.equal(view,undefined,path);
    assert.equal(args.length,0,path);
    assert.notEqual(Object.getPrototypeOf(self),local.prototype,path);
    assert.equal(ctx.ArrayBuffer.isView(self),true,path);
    view = self;
    before = Object.getPrototypeOf(view);
    foreignBuffer = slots.original(view);
    assert.deepEqual([...view],desc,path);
    const result = Reflect.apply(fn,self,args);
    assert.equal(result,view,path);
    assert.equal(Object.getPrototypeOf(result),before,path);
    assert.equal(slots.original(result),foreignBuffer,path);
    assert.deepEqual([...result],asc,path);
    return result;
  }});
  ctx.assert.compareArray = new Proxy(ctx.assert.compareArray,{apply(fn,self,args) {
    assert.equal(self,ctx.assert,path);
    assert.equal(args.length,2,path);
    assert.equal(args[0],view,path);
    assert.equal(expected,undefined,path);
    expected = args[1];
    assert.notEqual(expected,view,path);
    const other = slots.original(expected);
    assert.notEqual(other,foreignBuffer,path);
    slots.state(expected,other,3,false);
    assert.deepEqual([...expected],asc,path);
    comparing = true;
    const result = Reflect.apply(fn,self,args);
    comparing = false;
    assert.equal(result,undefined,path);
    return result;
  }});
  ctx.assert._isSameValue = new Proxy(ctx.assert._isSameValue,{apply(fn,self,args) {
    assert.equal(self,ctx.assert,path);
    assert.equal(comparing,true,path);
    assert.ok(cursor < asc.length,path);
    const value = asc[cursor++];
    assert.deepEqual([...args],[value,value],path);
    const answer = Reflect.apply(fn,self,args);
    assert.equal(answer,true,path);
    return answer;
  }});
  return output => {
    assert.equal(output,undefined,path);
    assert.equal(cursor,asc.length,path);
    const g = new Script("g2").runInContext(ctx,{timeout:1000});
    assert.notEqual(g.Int32Array,local,path);
    assert.equal(before,g.Int32Array.prototype,path);
    typedSlots(g,path,g.Int32Array).state(view,foreignBuffer,3,false);
    assert.deepEqual([...view],asc,path);
  };
});
