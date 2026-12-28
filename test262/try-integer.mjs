import assert from "node:assert/strict";
import { bindings, instrument, makeObserver, noFailure } from "./try-flow.mjs";

const cases = new Map([
  ["test/language/statements/try/S12.14_A17.js",{"sha256":"2cc0e76ac15d2e89e3ed1f716fad2c9c0590a3d1a03c0be467c20e8049bafcd1","probes":6}],
]);


function details(ctx,path,v) {
  assert.equal(typeof v,"object",path);
  assert.equal(Object.getPrototypeOf(v),ctx.Integer.prototype,path);
  const d = Object.getOwnPropertyDescriptor(v,"value");
  assert.equal(Reflect.ownKeys(v).length,1,path);
  assert.equal(d.writable,true,path);
  assert.equal(d.configurable,true,path);
  assert.equal(d.enumerable,true,path);
  assert.equal(typeof d.value,"string",path);
  assert.ok(d.value === "ReferenceError" || d.value.startsWith("ReferenceError: "),path);
}

function trace(ctx,path) {
  const inputs = [13,NaN,0,Infinity,-1.23,ctx.Math.LN2];
  const rounded = [13,NaN,0,Infinity,-2,0];
  assert.equal(ctx.Math.LN2,0.6931471805599453,path);
  const references = new Set();
  const objects = [];
  let i = 0, phase = "floor", nextValue;
  ctx.Math.floor = new Proxy(ctx.Math.floor,{
    apply(fn,receiver,args) {
      assert.ok(i < inputs.length,path);
      assert.equal(phase,"floor",path);
      assert.equal(receiver,ctx.Math,path);
      assert.equal(args.length,1,path);
      assert.equal(args[0],inputs[i],path);
      assert.equal(ctx.i,i+1,path);
      const value = Reflect.apply(fn,receiver,args);
      assert.equal(value,rounded[i],path);
      phase = value === inputs[i] ? "predicate" : "toString";
      return value;
    }
  });
  ctx.isNaN = new Proxy(ctx.isNaN,{
    apply(fn,receiver,args) {
      assert.equal(phase,"predicate",path);
      assert.equal(args.length,1,path);
      assert.equal(args[0],inputs[i],path);
      const result = Reflect.apply(fn,receiver,args);
      assert.equal(result,false,path);
      nextValue = inputs[i];
      phase = "store";
      return result;
    }
  });
  ctx.Error.prototype.toString = new Proxy(ctx.Error.prototype.toString,{
    apply(fn,receiver,args) {
      assert.equal(phase,"toString",path);
      assert.equal(args.length,0,path);
      assert.equal(Object.getPrototypeOf(receiver),ctx.ReferenceError.prototype,path);
      assert.equal(receiver.name,"ReferenceError",path);
      assert.ok(!references.has(receiver),path);
      references.add(receiver);
      nextValue = Reflect.apply(fn,receiver,args);
      assert.equal(typeof nextValue,"string",path);
      phase = "store";
      return nextValue;
    }
  });
  // Instrument the first write in this realm only. Reproduce the
  // default own data descriptor on the actual constructor receiver.
  Object.defineProperty(ctx.Object.prototype,"value",{
    configurable:true,
    set(v) {
      assert.equal(phase,"store",path);
      assert.equal(Object.getPrototypeOf(this),ctx.Integer.prototype,path);
      assert.ok(!objects.includes(this),path);
      assert.equal(v,nextValue,path);
      assert.equal(ctx.i,i+1,path);
      Object.defineProperty(this,"value",{value:v,writable:true,enumerable:true,configurable:true});
      objects.push(this);
      i++;
      phase = "floor";
    }
  });
  return result => {
    assert.equal(phase,"floor",path);
    assert.equal(i,6,path);
    assert.equal(ctx.i,7,path);
    assert.equal(references.size,3,path);
    assert.equal(objects[5],result,path);
    details(ctx,path,result);
  };
}

export const observer = makeObserver(cases,(ctx,row,mode,spec,source) => {
  const { path } = row;
  const clean = noFailure(ctx,path);
  assert.ok(!("INVALID_INTEGER_VALUE" in ctx),path);
  return result => {
    clean();
    assert.equal(ctx.Integer.length,2,path);
    assert.equal(ctx.checkValue.length,1,path);
    bindings(ctx,path,["i","Integer","checkValue","value","exception","e","INVALID_INTEGER_VALUE"],
      new Map([["i",7],["Integer",ctx.Integer],["checkValue",ctx.checkValue]]));
    details(ctx,path,result);
    instrument(row,mode,spec,source,other => trace(other,path));
  };
});
