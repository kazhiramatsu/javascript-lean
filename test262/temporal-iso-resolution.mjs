import assert from "node:assert/strict";
import { Script } from "node:vm";

const files = new Map([
  ["PlainDate",7],["PlainDateTime",8],["PlainMonthDay",7],["PlainYearMonth",7],["ZonedDateTime",8],
].map(([family,count]) => ["test/built-ins/Temporal/"+family+"/from/calendarresolvefields-error-ordering.js",
  {family,count,profile:"temporalISOResolution",features:["Temporal"]}]));

export const isoResolutionSite = path => files.get(path);

const globals = new Script("({T:Temporal,H:assert,O:Object,TypeError,RangeError})");
const names = new Set(["year","month","monthCode","day","hour","timeZone"]);

// Check the error actually raised by the original call in this realm. Track the
// original input objects without installing accessors on them.
export function observeISOResolution(row,script,ctx) {
  return observeFromThrows(row,script,ctx,isoResolutionSite(row.path));
}

export function observeFromThrows({path},script,ctx,{family,count},inspect) {
  const {T,H,O,TypeError,RangeError} = globals.runInContext(ctx,{timeout:1000});
  const ctor = T[family], pending = new Set(), thrown = new Set(), inputs = new Map();
  const snapshot = record => Reflect.ownKeys(record).map(k => [k,Object.getOwnPropertyDescriptor(record,k)]);
  const remember = obj => {
    assert.equal(O.getPrototypeOf(obj),O.prototype,path);
    assert.ok(!inputs.has(obj),path);
    const data = snapshot(obj);
    for (const [key,d] of data) {
      assert.deepEqual(d,{value:d.value,writable:true,configurable:true,enumerable:true},path);
      assert.ok(names.has(key) || key === "overflow",path);
    }
    inputs.set(obj,data);
  };
  let expected, checked = 0;
  ctor.from = new Proxy(ctor.from,{apply(fn,self,args) {
    assert.equal(self,ctor,path);
    assert.ok(expected && pending.size === 0 && checked === thrown.size,path);
    assert.ok(args.length === 1 || args.length === 2,path);
    remember(args[0]);
    inspect?.(args[0],expected,args.length);
    for (const k of Reflect.ownKeys(args[0])) assert.ok(names.has(k),path);
    if (family === "ZonedDateTime") assert.equal(args[0].timeZone,"UTC",path);
    if (args.length === 2) {
      remember(args[1]);
      assert.deepEqual(Reflect.ownKeys(args[1]),["overflow"],path);
      assert.equal(args[1].overflow,"reject",path);
    }
    try {
      Reflect.apply(fn,self,args);
    } catch (e) {
      assert.equal(e.constructor,expected,path);
      assert.equal(O.getPrototypeOf(e),expected.prototype,path);
      assert.ok(!thrown.has(e),path);
      thrown.add(e);
      pending.add(e);
      throw e;
    }
    assert.fail(path);
  }});
  H.throws = new Proxy(H.throws,{apply(fn,self,args) {
    assert.equal(self,H,path);
    assert.equal(expected,undefined,path);
    assert.ok(args[0] === TypeError || args[0] === RangeError,path);
    expected = args[0];
    const result = Reflect.apply(fn,self,args);
    assert.equal(pending.size,1,path);
    pending.clear();
    ++checked;
    expected = undefined;
    return result;
  }});
  assert.equal(script.runInContext(ctx,{timeout:3000}),undefined,path);
  assert.equal(checked,count,path);
  assert.equal(thrown.size,count,path);
  for (const [obj,data] of inputs) assert.deepEqual(snapshot(obj),data,path);
}
