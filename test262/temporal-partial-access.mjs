import assert from "node:assert/strict";
import { Script } from "node:vm";

const source = "test/built-ins/Temporal/PlainDateTime/prototype/with/calendar-temporal-object-throws.js";
export const partialAccessSite = path => path === source
  ? {profile:"temporalPartialAccess",features:["Temporal"]} : undefined;
const intrinsics = new Script("({T:Temporal,O:Object,A:assert,E:TypeError})");
const finalBindings = new Script("({datetime,values})");
const fields = ["calendar","timeZone"];

// In an independent realm, count getter invocations even if an
// implementation accidentally catches and suppresses their exceptions.
export function observePartialAccess({path},script,ctx) {
  assert.equal(path,source);
  const {T,O,A,E} = intrinsics.runInContext(ctx,{timeout:1000});
  const built = [], handles = [], failures = new Set(), arrows = new Set();
  const factories = [
    ...["PlainDate","PlainDateTime","PlainMonthDay","PlainTime","PlainYearMonth","ZonedDateTime"]
      .map(k=>[T[k],"from",T[k].prototype]),
    ...["DateTime","Date","Time"].map(k=>[T.Now,"plain"+k+"ISO",T["Plain"+k].prototype]),
  ];
  let active, receiver, thrown, reads = 0;
  for (const [base,key,proto] of factories) {
    base[key] = new Proxy(base[key],{apply(fn,self,args) {
      assert.equal(self,base,path);
      assert.equal(factories[built.length][0],base,path);
      assert.equal(factories[built.length][1],key,path);
      assert.equal(handles.length,0,path);
      assert.equal(args.length,base === T.Now ? 0 : 1,path);
      const value = Reflect.apply(fn,self,args);
      assert.equal(Object.getPrototypeOf(value),proto,path);
      assert.ok(!built.includes(value),path);
      built.push(value);
      return value;
    }});
  }
  O.defineProperty = new Proxy(O.defineProperty,{apply(fn,self,args) {
    const [value,key,d] = args;
    assert.equal(self,O,path);
    assert.equal(args.length,3,path);
    assert.equal(built.length,9,path);
    assert.equal(value,built[failures.size],path);
    assert.equal(Math.floor(handles.length/2),failures.size,path);
    assert.equal(key,fields[handles.length%2],path);
    assert.equal(Object.hasOwn(value,key),false,path);
    assert.deepEqual(Reflect.ownKeys(d),["get"],path);
    assert.equal(typeof d.get,"function",path);
    const get = new Proxy(d.get,{apply(original,receiver,inputs) {
      ++reads;
      return Reflect.apply(original,receiver,inputs);
    }});
    handles.push(get);
    const result = Reflect.apply(fn,self,[value,key,{get}]);
    assert.equal(result,value,path);
    return result;
  }});
  function inspect(value,i) {
    for (let k=0;k<2;k++)
      assert.deepEqual(Object.getOwnPropertyDescriptor(value,fields[k]),{
        get:handles[2*i+k],set:undefined,enumerable:false,configurable:false,
      },path);
  }
  const proto = T.PlainDateTime.prototype;
  proto.with = new Proxy(proto.with,{apply(fn,self,args) {
    const i = failures.size;
    assert.ok(active && !thrown,path);
    assert.equal(handles.length,2*i+2,path);
    assert.equal(args.length,1,path);
    assert.equal(args[0],built[i],path);
    assert.equal(Object.getPrototypeOf(self),proto,path);
    if (!receiver) receiver = self;
    assert.equal(self,receiver,path);
    assert.ok(!built.includes(self),path);
    inspect(args[0],i);
    try {
      Reflect.apply(fn,self,args);
    } catch (err) {
      assert.equal(Object.getPrototypeOf(err),E.prototype,path);
      assert.equal(err.constructor,E,path);
      assert.ok(!failures.has(err),path);
      failures.add(err);
      thrown = err;
      throw err;
    }
    assert.fail(path);
  }});
  A.throws = new Proxy(A.throws,{apply(fn,self,args) {
    assert.equal(self,A,path);
    assert.equal(args[0],E,path);
    assert.equal(typeof args[1],"function",path);
    assert.equal(args[2],"throws with temporal object",path);
    assert.ok(!active && !arrows.has(args[1]),path);
    active = args[1];
    arrows.add(active);
    const result = Reflect.apply(fn,self,args);
    assert.ok(thrown,path);
    active = thrown = undefined;
    return result;
  }});
  assert.equal(script.runInContext(ctx,{timeout:3000}),undefined,path);
  assert.deepEqual([built.length,handles.length,reads,arrows.size,failures.size],[9,18,0,9,9],path);
  const {datetime,values} = finalBindings.runInContext(ctx,{timeout:1000});
  assert.equal(datetime,receiver,path);
  assert.equal(values.length,9,path);
  built.forEach((v,i)=>{
    assert.equal(values[i],v,path);
    inspect(v,i);
  });
}
