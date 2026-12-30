import assert from "node:assert/strict";
import { Script } from "node:vm";

const shape = /^test\/built-ins\/Temporal\/(PlainDate|PlainDateTime|PlainYearMonth)\/prototype\/(add|subtract)\/makedate-float-arithmetic\.js$/;
const keys = ["days","hours","microseconds","milliseconds","minutes","months","nanoseconds","seconds","weeks","years"];

export function largeShiftSite(path) {
  const m=shape.exec(path);
  if (m) return {profile:"temporalLargeShift",family:m[1],method:m[2],features:["Temporal"]};
}

export function observeLargeShift({path},script,ctx) {
  const {family,method}=largeShiftSite(path);
  const lookup = expr => new Script(expr).runInContext(ctx,{timeout:1000});
  const {Temporal:T,assert:A,RangeError:R,Object:O}=lookup("({Temporal,assert,RangeError,Object})");
  const proto=T[family].prototype, ym=family==="PlainYearMonth";
  const items=[], errors=new Set(), count=ym?2:4;
  let checks=0, pending;
  proto[method]=new Proxy(proto[method],{
    apply(fn,self,args) {
      assert.equal(items.length,checks,path);
      assert.ok(items.length<count,path);
      assert.equal(args.length,1,path);
      const [record]=args, reads=[], i=items.length;
      assert.equal(Object.getPrototypeOf(self),proto,path);
      assert.equal(Object.getPrototypeOf(record),O.prototype,path);
      const sign=i%2===0?1:-1;
      const expected=i<2?{years:sign*292278002}:{weeks:sign*4294967295,days:sign*76694882661};
      assert.deepEqual(Reflect.ownKeys(record),Reflect.ownKeys(expected),path);
      assert.deepEqual({...record},expected,path);
      items.push({self,record});
      const watched=new Proxy(record,{
        get(target,key,receiver) {
          reads.push(key);
          return Reflect.get(target,key,receiver);
        },
      });
      try { return Reflect.apply(fn,self,[watched]); }
      catch(e) {
        assert.ok(e instanceof R && e.constructor===R && !errors.has(e),path);
        assert.deepEqual(reads,keys,path);
        errors.add(e);
        throw e;
      }
    },
  });
  A.throws=new Proxy(A.throws,{
    apply(fn,self,args) {
      assert.equal(args.length,3,path);
      assert.equal(args[0],R,path);
      assert.equal(typeof args[1],"function",path);
      assert.equal(items.length,checks,path);
      assert.equal(pending,undefined,path);
      pending=args[2];
      const result=Reflect.apply(fn,self,args);
      assert.equal(++checks,items.length,path);
      assert.equal(errors.size,checks,path);
      items[checks-1].message=pending;
      pending=undefined;
      return result;
    },
  });
  assert.equal(script.runInContext(ctx,{timeout:1800}),undefined,path);
  const {instance,cases}=lookup("({instance,cases})");
  assert.equal(checks,count,path);
  assert.equal(cases.length,count,path);
  assert.equal(new Set(cases).size,count,path);
  assert.equal(new Set(items.map(x=>x.record)).size,count,path);
  for (const [i,{self,record,message}] of items.entries()) {
    assert.equal(self,instance,path);
    assert.equal(record,cases[i][0],path);
    assert.equal(message,cases[i][1]+" put the result out of range",path);
  }
}
