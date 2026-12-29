import assert from "node:assert/strict";
import { Script } from "node:vm";
import { validateYear, verifyDate } from "./temporal-merge.mjs";

const pattern = /^test\/intl402\/Temporal\/(PlainDate|PlainDateTime|ZonedDateTime)\/prototype\/with\/wrapping-at-end-of-month-(buddhist|coptic|ethioaa|ethiopic|gregory|japanese)\.js$/;
export const isMonthEnd = path => pattern.test(path);

const after = new Script('({calendar,options,year,month,own:Object.getOwnPropertyDescriptor(globalThis,"month")})');

// There are four observable property operations per month after creation.
// The second call must reuse the first date even after a result was read.
export function observeEnd(row, script, original, ctx) {
  const path = row.path;
  const [,family,calendar] = path.match(pattern);
  const initial = after.runInContext(original,{timeout:1000});
  assert.equal(initial.calendar,calendar,path);
  const plan = validateYear(calendar,initial.year);
  const C = ctx.Temporal[family], P = C.prototype, events = [];
  const from = C.from, change = P.with;
  const getters = ["daysInMonth","day"].map(key => [key,Object.getOwnPropertyDescriptor(P,key)]);
  C.from = new Proxy(from, {
    apply(fn,self,args) {
      assert.equal(self,C,path);
      assert.equal(args.length,1,path);
      const date = Reflect.apply(fn,self,args);
      events.push(["from",date,args[0]]);
      return date;
    },
  });
  for (const [key,d] of getters) {
    assert.equal(typeof d.get,"function",path);
    Object.defineProperty(P,key,{ ...d, get:new Proxy(d.get,{
      apply(fn,self,args) {
        assert.equal(args.length,0,path);
        const day = Reflect.apply(fn,self,args);
        events.push([key,self,day]);
        return day;
      },
    }) });
  }
  P.with = new Proxy(change, {
    apply(fn,self,args) {
      let value;
      try {
        value = Reflect.apply(fn,self,args);
      } catch (e) {
        assert.equal(e.constructor,ctx.RangeError,path);
        events.push(["reject",self,args,e]);
        throw e;
      }
      events.push(["constrain",self,args,value]);
      return value;
    },
  });
  script.runInContext(ctx,{timeout:1200});
  for (const [key,d] of getters) Object.defineProperty(P,key,d);
  C.from = from;
  P.with = change;
  const last = after.runInContext(ctx,{timeout:1000});
  for (const state of [initial,last]) {
    assert.equal(state.calendar,calendar,path);
    assert.equal(state.year,initial.year,path);
    assert.equal(state.options.overflow,"reject",path);
    assert.equal(state.month,plan.widths.length+1,path);
    assert.deepEqual([state.own.value,state.own.writable,state.own.enumerable,state.own.configurable],
      [state.month,true,true,false],path);
  }
  const used = new Set();
  assert.equal(events.length,5*plan.widths.length,path);
  for (const [index,width] of plan.widths.entries()) {
    const five = events.slice(index*5,index*5+5);
    assert.deepEqual(five.map(e => e[0]),["from","daysInMonth","constrain","day","reject"],path);
    const [[,date,bag],[,read,n],[,left,args,out],[,result,day],[,right,failed,error]] = five;
    for (const v of [date,bag,args[0],out,failed[0],error]) {
      assert.ok(!used.has(v),path);
      used.add(v);
    }
    for (const r of [read,left,right]) assert.equal(r,date,path);
    assert.equal(result,out,path);
    assert.deepEqual([bag.year,bag.month,bag.day,bag.calendar],[initial.year,index+1,1,calendar],path);
    assert.deepEqual([args.length,failed.length,n,day],[1,2,width,width],path);
    assert.equal(failed[1],last.options,path);
    for (const input of [args[0],failed[0]]) {
      assert.deepEqual(Object.keys(input),["day"],path);
      assert.equal(input.day,width+1,path);
    }
    for (const [object,expected] of [[date,1],[out,width]]) {
      assert.equal(Object.getPrototypeOf(object),P,path);
      assert.deepEqual([object.year,object.month,object.day],[initial.year,index+1,expected],path);
      verifyDate(object,family,calendar,path);
    }
  }
}
