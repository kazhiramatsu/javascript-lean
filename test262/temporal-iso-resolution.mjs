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

export function observeFromThrows({path},script,ctx,{family,count,allowMinute},inspect,disputed = []) {
  const field = k => names.has(k) || (allowMinute && k === "minute");
  const {T,H,O,TypeError,RangeError} = globals.runInContext(ctx,{timeout:1000});
  const ctor = T[family], pending = new Set(), thrown = new Set(), inputs = new Map();
  const snapshot = record => Reflect.ownKeys(record).map(k => [k,Object.getOwnPropertyDescriptor(record,k)]);
  const remember = obj => {
    assert.equal(O.getPrototypeOf(obj),O.prototype,path);
    assert.ok(!inputs.has(obj),path);
    const data = snapshot(obj);
    for (const [key,d] of data) {
      assert.deepEqual(d,{value:d.value,writable:true,configurable:true,enumerable:true},path);
      assert.ok(field(key) || key === "overflow",path);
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
    for (const k of Reflect.ownKeys(args[0])) assert.ok(field(k),path);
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
    const different = disputed.includes(checked+1);
    if (different) assert.equal(args[0],TypeError,path);
    expected = different ? RangeError : args[0];
    let result;
    if (different) {
      const message = args[2]+" Expected a TypeError but got a RangeError";
      if (checked === 2) assert.equal(message,isoFailure,path);
      assert.throws(()=>Reflect.apply(fn,self,args),err=>
        err.constructor === ctx.Test262Error && err.message === message,path);
    } else result = Reflect.apply(fn,self,args);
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

const mismatched = new Map([
  ["test/built-ins/Temporal/PlainDateTime/from/calendarresolvefields-error-ordering.js","151eb34e1ea5e305ab7d4517fd79a6dc5bf0175d20afa6fb3bd011c4690008b8"],
  ["test/built-ins/Temporal/PlainYearMonth/from/calendarresolvefields-error-ordering.js","cf84201ad0f88da4488d0294e13acf8d720cd6c7b7595c69de87ba34db9cf2e6"],
  ["test/built-ins/Temporal/ZonedDateTime/from/calendarresolvefields-error-ordering.js","961acea90953f254226c4c7cff23e4ab57b29ccd6d2abbd8f4a1400ba7bd5589"],
]);
export const isoConflict = path => mismatched.has(path);
export const isoFiles = [...mismatched.keys()];
export const isoFailure = "Missing month throws TypeError before out-of-range year throws RangeError Expected a TypeError but got a RangeError";

export function validateISOConflict(row,profile) {
  assert.ok(isoConflict(row.path),row.path);
  assert.equal(profile,isoResolutionSite(row.path).profile,row.path);
  assert.equal(row.sha256,mismatched.get(row.path),row.path);
  assert.deepEqual([row.phase,row.type,row.flags,row.modes,row.features,row.includes,row.harness],
    ["positive",null,[],["sloppy","strict"],["Temporal"],[],["assert.js","sta.js"]],row.path);
}

// The original always stops at assertion 3. In a separate realm retain and
// check each mismatching error and harness failure before continuing.
export function observeISOConflict(row,script,original,ctx) {
  const {path} = row, site = isoResolutionSite(path);
  assert.throws(()=>script.runInContext(original,{timeout:3000}),
    err=>err.constructor===original.Test262Error && err.message===isoFailure,path);
  const disputed = site.family === "PlainYearMonth" ? [3] : [3,5];
  let index = 0;
  observeFromThrows(row,script,ctx,site,(bag,expected,argc)=>{
    ++index;
    if (index === 3) {
      assert.equal(expected,ctx.RangeError,path);
      assert.equal(bag.year,1000000000,path);
      assert.equal(argc,1,path);
      assert.ok(!Object.hasOwn(bag,"month") && !Object.hasOwn(bag,"monthCode"),path);
    } else if (index === 5 && disputed.length>1) {
      assert.equal(expected,ctx.RangeError,path);
      assert.equal(bag.hour,25,path);
      assert.equal(argc,2,path);
      assert.equal(Object.hasOwn(bag,"day"),false,path);
    }
  },disputed);
  assert.equal(index,site.count,path);
}
