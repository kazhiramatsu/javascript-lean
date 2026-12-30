import assert from "node:assert/strict";
import { Script } from "node:vm";
import { observeFromThrows } from "./temporal-iso-resolution.mjs";

const files = new Map(["PlainDate","PlainDateTime","PlainYearMonth","ZonedDateTime"]
  .map(family=>["test/built-ins/Temporal/"+family+"/from/month-code-wrong-type.js",
    {family,count:6,profile:"temporalMonthType",features:["Temporal"],allowMinute:true}]));
export const monthTypeSite = path => files.get(path);
const globals = new Script("({A:Array,H:assert,E:TypeError})");

// The message and ParseMonthCode both ask the same object for a primitive.
// Observe the original iterator, values, diagnostic, and both conversions.
export function observeMonthType(row,script,ctx) {
  const {path} = row, site = monthTypeSite(path);
  const {A,H,E} = globals.runInContext(ctx,{timeout:1000});
  let values, conversions = 0, asserted = 0, entered = 0, checking = false;
  A.prototype[Symbol.iterator] = new Proxy(A.prototype[Symbol.iterator],{apply(fn,self,args) {
    assert.ok(!values && A.isArray(self),path);
    assert.equal(self.length,site.count,path);
    assert.deepEqual([self[0],self[1],self[2],typeof self[3],self[4]],[5,5n,false,"symbol",null],path);
    values = self;
    const box = self[5];
    assert.deepEqual(Reflect.ownKeys(box),["toString"],path);
    box.toString = new Proxy(box.toString,{apply(f,receiver,argv) {
      assert.equal(receiver,box,path);
      assert.equal(argv.length,0,path);
      assert.equal(checking,conversions === 1,path);
      assert.equal(entered,5 + conversions++,path);
      const n = Reflect.apply(f,receiver,argv);
      assert.equal(n,5,path);
      return n;
    }});
    return Reflect.apply(fn,self,args);
  }});
  H.throws = new Proxy(H.throws,{apply(fn,self,args) {
    const i = asserted++;
    assert.equal(i,entered,path);
    assert.equal(conversions,i === 5 ? 1 : 0,path);
    assert.equal(args[0],E,path);
    assert.equal(args[2],i === 3 ? "Symbol should be rejected as month code" :
      "month code "+["5","5","false",null,"null","5"][i]+" should be rejected",path);
    checking = true;
    const result = Reflect.apply(fn,self,args);
    checking = false;
    assert.equal(entered,asserted,path);
    assert.equal(conversions,i === 5 ? 2 : 0,path);
    return result;
  }});
  observeFromThrows(row,script,ctx,site,(bag,expected,argc)=>{
    assert.ok(checking && values,path);
    assert.equal(argc,1,path);
    assert.equal(expected,E,path);
    assert.equal(bag.year,2026,path);
    assert.equal(bag.monthCode,values[entered++],path);
    if (site.family !== "PlainYearMonth") assert.equal(bag.day,1,path);
    if (site.family.endsWith("DateTime")) assert.deepEqual([bag.hour,bag.minute],[12,34],path);
  });
  assert.deepEqual([asserted,entered,conversions],[site.count,site.count,2],path);
}
