import assert from "node:assert/strict";
import { Script } from "node:vm";
import { wrapUnitMethod as wrap } from "./temporal-unit-order.mjs";

const pattern = /^test\/built-ins\/Temporal\/Duration\/prototype\/(add|subtract)\/argument-string\.js$/;
const fields = ["years","months","weeks","days","hours","minutes","seconds",
  "milliseconds","microseconds","nanoseconds"];
const keys = fields.slice().sort();
const realm = new Script("({D:Temporal.Duration,H:TemporalHelpers,A:assert,R:RangeError,O:Object.prototype})");
const vars = new Script("[duration,result]");

export function stringSumSite(path) {
  const hit = pattern.exec(path);
  if (!hit) return;
  return {op:hit[1],profile:"temporalStringSum",features:["Temporal"]};
}

export function observeStringSum({path},script,ctx) {
  const {D,H,A,R,O} = realm.runInContext(ctx,{timeout:1000});
  const {op} = stringSumSite(path);
  const sub = op==="subtract";
  const bag = sub?{days:3,hours:1,minutes:10}:{days:1,minutes:5};
  const operand = sub?"P1DT5M":"P2DT5M";
  const before = fields.map(k=>bag[k]??0);
  const read = obj=>fields.map(k=>obj[k]);
  let receiver, result, thrown, expected, state = "from";
  wrap(D,"from",(fn,self,args)=>{
    assert.equal(state,"from",path);
    assert.equal(self,D,path);
    assert.equal(args.length,1,path);
    assert.equal(Object.getPrototypeOf(args[0]),O,path);
    assert.deepEqual(Reflect.ownKeys(args[0]),Object.keys(bag),path);
    assert.deepEqual({...args[0]},bag,path);
    const order = [];
    const proxy = new Proxy(args[0],{get(obj,k,r) {
      order.push(k);
      return Reflect.get(obj,k,r);
    }});
    receiver = Reflect.apply(fn,self,[proxy]);
    assert.deepEqual(order,keys,path);
    assert.equal(Object.getPrototypeOf(receiver),D.prototype,path);
    assert.deepEqual(read(receiver),before,path);
    state = "valid";
    return receiver;
  });
  wrap(D.prototype,op,(fn,self,args)=>{
    assert.equal(self,receiver,path);
    assert.equal(args.length,1,path);
    if (state==="valid") {
      assert.equal(args[0],operand,path);
      const [,d,m] = /^P(\d+)DT(\d+)M$/.exec(args[0]);
      const sign = sub?-1:1;
      const total = (before[3]+sign*Number(d))*1440 + before[4]*60 + before[5]+sign*Number(m);
      expected = [0,0,0,Math.trunc(total/1440),Math.trunc(total/60)%24,total%60,0,0,0,0];
      result = Reflect.apply(fn,self,args);
      assert.notEqual(result,receiver,path);
      assert.equal(Object.getPrototypeOf(result),D.prototype,path);
      assert.deepEqual(read(result),expected,path);
      state = "fields";
      return result;
    }
    assert.equal(state,"invalid",path);
    assert.equal(args[0],"2DT5M",path);
    try { Reflect.apply(fn,self,args); }
    catch (error) {
      assert.equal(Object.getPrototypeOf(error),R.prototype,path);
      assert.equal(error.constructor,R,path);
      thrown = error;
      state = "thrown";
      throw error;
    }
    assert.fail(path);
  });
  wrap(H,"assertDuration",(fn,self,args)=>{
    assert.equal(state,"fields",path);
    assert.equal(self,H,path);
    assert.equal(args[0],result,path);
    assert.deepEqual(Array.from(args).slice(1),[...expected,"String argument should be supported"],path);
    const value = Reflect.apply(fn,self,args);
    state = "throws";
    return value;
  });
  wrap(A,"throws",(fn,self,args)=>{
    assert.equal(state,"throws",path);
    assert.equal(self,A,path);
    assert.equal(args.length,3,path);
    assert.equal(args[0],R,path);
    assert.equal(args[2],"Invalid string argument should throw",path);
    const callback = new Proxy(args[1],{apply(target,thisArg,values) {
      assert.equal(state,"throws",path);
      state = "invalid";
      try { Reflect.apply(target,thisArg,values); }
      catch (error) {
        assert.equal(state,"thrown",path);
        assert.equal(error,thrown,path);
        state = "caught";
        throw error;
      }
      assert.fail(path);
    }});
    const value = Reflect.apply(fn,self,[R,callback,args[2]]);
    assert.equal(state,"caught",path);
    state = "done";
    return value;
  });
  assert.equal(script.runInContext(ctx,{timeout:3000}),undefined,path);
  assert.equal(state,"done",path);
  const [left,right] = vars.runInContext(ctx,{timeout:1000});
  assert.equal(left,receiver,path);
  assert.equal(right,result,path);
  assert.deepEqual(read(left),before,path);
  assert.deepEqual(read(right),expected,path);
}
