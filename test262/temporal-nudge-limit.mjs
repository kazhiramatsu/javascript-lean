import assert from "node:assert/strict";
import { Script } from "node:vm";

const shape = /^test\/built-ins\/Temporal\/(PlainDate|PlainDateTime|PlainYearMonth)\/prototype\/(since|until)\/throws-if-rounded-date-outside-valid-iso-range\.js$/;
export function nudgeLimitSite(path) {
  const m = shape.exec(path);
  if (m) return {profile:"temporalNudgeLimit",family:m[1],method:m[2],features:["Temporal"]};
}

export function observeNudgeLimit({path},script,ctx) {
  const {family,method} = nudgeLimitSite(path);
  const {Temporal:T,assert:A,RangeError:R,Object:O} =
    new Script("({Temporal,assert,RangeError,Object})").runInContext(ctx,{timeout:1000});
  const proto=T[family].prototype, ym=family==="PlainYearMonth";
  let checks=0,calls=0,error;
  const reads=[];
  A.throws=new Proxy(A.throws,{
    apply(fn,self,args) {
      assert.equal(++checks,1,path);
      assert.equal(args.length,2,path);
      assert.equal(args[0],R,path);
      assert.equal(typeof args[1],"function",path);
      assert.equal(calls,0,path);
      const result=Reflect.apply(fn,self,args);
      assert.equal(calls,1,path);
      assert.ok(error instanceof R && error.constructor===R,path);
      return result;
    },
  });
  proto[method]=new Proxy(proto[method],{
    apply(fn,self,args) {
      assert.equal(++calls,checks,path);
      assert.equal(args.length,2,path);
      const [to,bag]=args;
      assert.equal(self,ctx.from,path);
      assert.equal(to,ctx.to,path);
      assert.equal(bag,ctx.options,path);
      assert.notEqual(self,to,path);
      for (const [x,year] of [[self,1970],[to,1971]]) {
        assert.equal(Object.getPrototypeOf(x),proto,path);
        assert.deepEqual([x.year,x.month,x.calendarId],[year,1,"iso8601"],path);
        if (!ym) assert.equal(x.day,1,path);
      }
      assert.equal(Object.getPrototypeOf(bag),O.prototype,path);
      assert.deepEqual(Reflect.ownKeys(bag),ym?["roundingIncrement"]:["roundingIncrement","smallestUnit"],path);
      assert.equal(bag.roundingIncrement,100_000_000,path);
      assert.equal(bag.smallestUnit,ym?undefined:"months",path);
      const watched=new Proxy(bag,{
        get(obj,key,receiver) {
          reads.push(key);
          return Reflect.get(obj,key,receiver);
        },
      });
      try { return Reflect.apply(fn,self,[to,watched]); }
      catch (e) { error=e; throw e; }
    },
  });
  assert.equal(script.runInContext(ctx,{timeout:1600}),undefined,path);
  assert.deepEqual([checks,calls],[1,1],path);
  assert.deepEqual(reads,["largestUnit","roundingIncrement","roundingMode","smallestUnit"],path);
}
