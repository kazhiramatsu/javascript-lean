import assert from "node:assert/strict";
import { Script } from "node:vm";
import { observeFromThrows } from "./temporal-iso-resolution.mjs";

const files = new Map(["PlainDate","PlainDateTime","PlainMonthDay","PlainYearMonth","ZonedDateTime"]
  .map(family=>["test/built-ins/Temporal/"+family+"/from/monthcode-invalid.js",
    {family,count:family === "PlainMonthDay" ? 30 : 13,profile:"temporalMonthPriority",features:["Temporal"]}]));

export const monthPrioritySite = path => files.get(path);
const env = new Script("({A:Array,R:RangeError,T:TypeError})");

// Preserve the callback's receiver, arguments, array identity and exceptions.
export function observeMonthPriority(row,script,ctx) {
  const {path} = row, site = monthPrioritySite(path);
  const {A,R,T} = env.runInContext(ctx,{timeout:1000});
  const monthDay = site.family === "PlainMonthDay";
  const years = new Set(), arrays = new Set();
  let callbacks = 0, direct = 0, current, column;
  A.prototype.forEach = new Proxy(A.prototype.forEach,{apply(fn,self,args) {
    assert.equal(args.length,1,path);
    assert.ok(A.isArray(self) && !arrays.has(self),path);
    arrays.add(self);
    const first = arrays.size === 1;
    assert.equal(self.length,first ? 3 : 7,path);
    let index = 0;
    const callback = new Proxy(args[0],{apply(f,receiver,argv) {
      assert.equal(argv[2],self,path);
      assert.equal(argv[1],index,path);
      assert.equal(argv[0],self[index++],path);
      assert.equal(typeof argv[0],"string",path);
      current = argv[0];
      column = 0;
      ++callbacks;
      const ret = Reflect.apply(f,receiver,argv);
      assert.equal(column,monthDay ? (first ? 2 : 3) : 1,path);
      current = undefined;
      return ret;
    }});
    const result = Reflect.apply(fn,self,[callback]);
    assert.equal(index,self.length,path);
    return result;
  }});
  observeFromThrows(row,script,ctx,site,(bag,expected,argc)=>{
    assert.equal(argc,1,path);
    if (current !== undefined) {
      assert.equal(expected,R,path);
      assert.equal(bag.monthCode,current,path);
      if (column === 0) assert.equal(Object.hasOwn(bag,"month"),false,path);
      else if (arrays.size === 1) assert.equal(bag.month,1,path);
      else {
        const m = Number(current.slice(1,3)) + (current.length - 3);
        assert.equal(bag.month,column === 1 ? m : Math.min(12,Math.max(1,m)),path);
      }
      ++column;
    } else {
      ++direct;
      if (typeof bag.year === "symbol") {
        assert.ok(!years.has(bag.year),path);
        years.add(bag.year);
        assert.equal(expected,/^M[0-9]{2}L$/.test(bag.monthCode) ? T : R,path);
      } else {
        assert.equal(expected,R,path);
        assert.notEqual(bag.month,Number(bag.monthCode.slice(1,3)),path);
      }
    }
  });
  assert.equal(callbacks,10,path);
  assert.equal(arrays.size,2,path);
  assert.equal(direct,3,path);
  assert.equal(years.size,2,path);
}
