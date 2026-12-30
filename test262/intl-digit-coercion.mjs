// Replay in a fresh second realm after the unchanged Script.
// Do not stringify object arguments to inspect them. The message at
// the membership assertion must cause the second primitive conversion.
import assert from "node:assert/strict";
import { digitReadKeys } from "./intl-digit-reads.mjs";

const increment = "test/intl402/NumberFormat/constructor-roundingIncrement.js";
const trailing = "test/intl402/NumberFormat/constructor-trailingZeroDisplay.js";
const object = Symbol("user conversion");
const numeric = [undefined,1,2,5,10,20,25,50,100,200,250,500,1000,2000,2500,5000,true,"2",object];
const labels = [undefined,"auto","stripIfInteger",object];

export function traceIntlDigitCoercion(ctx, script, path) {
  assert.ok(path === increment || path === trailing,path);
  const inc = path === increment;
  const inputs = inc ? numeric : labels;
  const first = inc ? "notation" : "roundingIncrement";
  const last = inc ? "roundingIncrement" : "trailingZeroDisplay";
  const method = inc ? "valueOf" : "toString";
  const returned = inc ? 5 : "stripIfInteger";
  const shape = inc ? [first,last,"minimumFractionDigits"] : [first,last];
  const source = Object.getOwnPropertyDescriptor(ctx.Intl,"NumberFormat");
  const ctor = source.value;
  const resolution = Object.getOwnPropertyDescriptor(ctor.prototype,"resolvedOptions");
  const parent = ctx.Object.prototype;
  const original = Object.getOwnPropertyDescriptor(parent,"valueOf");
  const restore = [];
  const seen = new Set();
  let row, count = 0;

  function checkPrevious() {
    if (!row) return;
    assert.ok(row.resolved,path);
    const script = row.input === object ? inc ?
      ["constructor","message"] : ["constructor","default","message"] : [];
    assert.deepEqual(row.events,script,path);
  }

  function wrap(o) {
    assert.equal(Object.getPrototypeOf(o),parent,path);
    assert.deepEqual(Reflect.ownKeys(o),[method],path);
    const d = Object.getOwnPropertyDescriptor(o,method);
    assert.equal(typeof d.value,"function",path);
    const owner = row;
    const v = new Proxy(d.value,{
      apply(fn,self,args) {
        assert.equal(row,owner,path);
        assert.equal(self,o,path);
        assert.equal(args.length,0,path);
        if (!row.resolved) assert.equal(row.keys.at(-1),last,path);
        row.events.push(row.resolved ? "message" : "constructor");
        const r = Reflect.apply(fn,self,args);
        assert.equal(r,returned,path);
        return r;
      },
    });
    restore.push(() => Object.defineProperty(o,method,d));
    Object.defineProperty(o,method,{...d,value:v});
    row.user = o;
  }

  const fallback = new Proxy(original.value,{
    apply(fn,self,args) {
      const v = Reflect.apply(fn,self,args);
      if (row && self === row.user && row.input === object) {
        assert.ok(row.resolved && !inc,path);
        assert.equal(args.length,0,path);
        assert.equal(v,self,path);
        row.events.push("default");
      }
      return v;
    },
  });
  const value = new Proxy(ctor,{
    apply() { assert.fail(path); },
    construct(fn,args,target) {
      checkPrevious();
      assert.equal(target,value,path);
      assert.ok(count < inputs.length,path);
      assert.equal(args.length,2,path);
      assert.equal(Object.getPrototypeOf(args[0]),ctx.Array.prototype,path);
      assert.deepEqual(Reflect.ownKeys(args[0]),["length"],path);
      assert.equal(args[0].length,0,path);
      const bag = args[1];
      assert.equal(Object.getPrototypeOf(bag),parent,path);
      assert.deepEqual(Reflect.ownKeys(bag),shape,path);
      assert.ok(!seen.has(bag),path);
      seen.add(bag);
      for (const k of [first,last]) {
        const d = Object.getOwnPropertyDescriptor(bag,k);
        assert.equal(typeof d.get,"function",path);
        assert.deepEqual(d,{get:d.get,set:undefined,enumerable:true,configurable:true},path);
      }
      row = {input:inputs[count++],keys:[],events:[],resolved:false};
      const input = new Proxy(bag,{
        get(o,k) {
          assert.equal(k,digitReadKeys[row.keys.length],path);
          row.keys.push(k);
          const x = Reflect.get(o,k,o);
          if (k === first) assert.equal(x,inc ? "standard" : 1,path);
          else if (k === last) {
            if (row.input === object) wrap(x);
            else assert.equal(x,row.input,path);
          } else if (inc && k === "minimumFractionDigits") assert.equal(x,3,path);
          else assert.equal(x,undefined,path);
          return x;
        },
      });
      row.instance = Reflect.construct(fn,[args[0],input]);
      assert.equal(Object.getPrototypeOf(row.instance),ctor.prototype,path);
      assert.deepEqual(row.keys,digitReadKeys,path);
      assert.deepEqual(row.events,row.input === object ? ["constructor"] : [],path);
      return row.instance;
    },
  });
  const read = new Proxy(resolution.value,{
    apply(fn,self,args) {
      assert.ok(row && !row.resolved,path);
      assert.equal(self,row.instance,path);
      assert.equal(args.length,0,path);
      const out = Reflect.apply(fn,self,args);
      const v = row.input === object ? returned : inc ? Number(row.input ?? 1) : row.input ?? "auto";
      assert.equal(Object.getPrototypeOf(out),parent,path);
      assert.deepEqual(Object.getOwnPropertyDescriptor(out,last),
        {value:v,writable:true,enumerable:true,configurable:true},path);
      row.resolved = true;
      return out;
    },
  });
  try {
    Object.defineProperty(ctx.Intl,"NumberFormat",{...source,value});
    Object.defineProperty(ctor.prototype,"resolvedOptions",{...resolution,value:read});
    Object.defineProperty(parent,"valueOf",{...original,value:fallback});
    assert.equal(script.runInContext(ctx,{timeout:2000}),undefined,path);
    checkPrevious();
    assert.equal(count,inputs.length,path);
  } finally {
    for (const undo of restore) undo();
    Object.defineProperty(parent,"valueOf",original);
    Object.defineProperty(ctor.prototype,"resolvedOptions",resolution);
    Object.defineProperty(ctx.Intl,"NumberFormat",source);
  }
}
