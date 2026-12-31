import assert from "node:assert/strict";
import { Script } from "node:vm";
import { wrapUnitMethod as wrap } from "./temporal-unit-order.mjs";

const pattern = /^test\/built-ins\/Temporal\/Duration\/prototype\/(add|subtract)\/no-calendar-units\.js$/;
const intrinsics = new Script("({T:Temporal,A:assert,R:RangeError,O:Object.prototype})");
const locals = new Script("[blank,withYears,withMonths,withWeeks,ok]");
const slots = ["years","months","weeks","days","hours","minutes","seconds",
  "milliseconds","microseconds","nanoseconds"];
const keys = [...slots].sort();
const inputs = [[],[1],[0,1],[0,0,1],[0,0,0,1]];
const marks = [0,0,1,2,3];

export function calendarSumSite(path) {
  const hit = pattern.exec(path);
  if (!hit) return;
  return {op:hit[1],profile:"temporalCalendarSum",features:["Temporal"]};
}

export function observeCalendarSum({path},script,ctx) {
  const {op} = calendarSumSite(path);
  const {T,A,R,O} = intrinsics.runInContext(ctx,{timeout:1000});
  const D = T.Duration;
  const objects = [], seen = new Set(), errors = new Set();
  let index = 0, state = "ready", caught;
  function fresh(obj,proto) {
    assert.equal(Object.getPrototypeOf(obj),proto,path);
    assert.ok(!seen.has(obj),path);
    seen.add(obj);
  }
  function unchanged() {
    objects.forEach((d,i)=>assert.deepEqual(slots.map(k=>d[k]),slots.map((_,j)=>inputs[i][j]??0),path));
  }
  const desc = Object.getOwnPropertyDescriptor(T,"Duration");
  Object.defineProperty(T,"Duration",{...desc,value:new Proxy(D,{
    construct(fn,args,target) {
      const n = objects.length;
      assert.equal(target,T.Duration,path);
      assert.equal(state,"ready",path);
      assert.equal(index,marks[n],path);
      assert.deepEqual(Array.from(args),inputs[n],path);
      const d = Reflect.construct(fn,args,target);
      fresh(d,D.prototype);
      objects.push(d);
      unchanged();
      return d;
    }
  })});
  wrap(D.prototype,op,(fn,self,args)=>{
    assert.equal(state,"entered",path);
    assert.equal(args.length,1,path);
    const k = index%3, field = slots[k], order = [];
    assert.equal(self,objects[index<3?k+1:4],path);
    let arg = args[0];
    if (index<6) assert.equal(arg,objects[index<3?0:k+1],path);
    else if (index<9) {
      fresh(arg,O);
      assert.deepEqual(Reflect.ownKeys(arg),[field],path);
      assert.equal(arg[field],1,path);
      arg = new Proxy(arg,{get(obj,key,receiver) {
        order.push(key);
        return Reflect.get(obj,key,receiver);
      }});
    } else {
      assert.equal(arg,["P1Y","P1M","P1W"][k],path);
    }
    try { Reflect.apply(fn,self,[arg]); }
    catch (e) {
      assert.deepEqual(order,index>=6&&index<9?keys:[],path);
      fresh(e,R.prototype);
      assert.equal(e.constructor,R,path);
      errors.add(e);
      unchanged();
      state = "thrown";
      caught = e;
      throw e;
    }
    assert.fail(path);
  });
  wrap(A,"throws",(fn,self,args)=>{
    assert.equal(state,"ready",path);
    assert.equal(self,A,path);
    assert.ok(index<12,path);
    assert.equal(objects.length,Math.min(5,index+2),path);
    assert.equal(args.length,3,path);
    assert.equal(args[0],R,path);
    assert.equal(typeof args[1],"function",path);
    const source = index<3 ? (op==="add"?"to receiver":"from receiver") :
      index<6?"duration":index<9?"property bag":"string";
    assert.equal(args[2],"should not "+op+" "+source+" with "+slots[index%3],path);
    const callback = new Proxy(args[1],{apply(body,receiver,values) {
      assert.equal(state,"called",path);
      state = "entered";
      try { Reflect.apply(body,receiver,values); }
      catch (e) {
        assert.equal(state,"thrown",path);
        assert.equal(e,caught,path);
        state = "caught";
        throw e;
      }
      assert.fail(path);
    }});
    state = "called";
    const value = Reflect.apply(fn,self,[R,callback,args[2]]);
    assert.equal(state,"caught",path);
    index++;
    state = "ready";
    return value;
  });
  assert.equal(script.runInContext(ctx,{timeout:3000}),undefined,path);
  assert.equal(state,"ready",path);
  assert.equal(index,12,path);
  assert.equal(errors.size,12,path);
  const ids = locals.runInContext(ctx,{timeout:1000});
  objects.forEach((d,i)=>assert.equal(ids[i],d,path));
  unchanged();
}
