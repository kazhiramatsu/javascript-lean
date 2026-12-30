import assert from "node:assert/strict";
import { wrapUnitMethod as wrap } from "./temporal-unit-order.mjs";

const formatPath = /^test\/built-ins\/Temporal\/(Instant|PlainDate|PlainDateTime|PlainMonthDay|PlainTime|PlainYearMonth|ZonedDateTime)\/prototype\/(toJSON|toString)\/(basic|year-format)\.js$/;
const yearInputs = [-100000,-10000,-9999,-1000,-999,-1,0,1,999,1000,9999,10000,100000];

export function jsonRenderSite(path) {
  const hit = formatPath.exec(path);
  if (!hit) return;
  const [,family,method,kind] = hit, table = kind === "basic";
  if (table ? method !== "toJSON" : family === "PlainMonthDay" || family === "PlainTime") return;
  const epoch = family === "Instant" || family === "ZonedDateTime";
  const count = table ? ["PlainDate","PlainMonthDay","PlainYearMonth"].includes(family) ? 2 : 4 : yearInputs.length;
  return {family,method,table,epoch,count,profile:"temporalJsonRender",
    features:table && epoch ? ["BigInt","Temporal"] : ["Temporal"]};
}

export function observeJsonRender({path},script,ctx) {
  const {family,method,table,epoch,count} = jsonRenderSite(path);
  const ctor = ctx.Temporal[family], proto = ctor.prototype, receivers = [];
  let options, pending, index = 0, reads = 0;
  const construct = new Proxy(ctor,{construct(fn,args,target) {
    assert.equal(target,construct,path);
    if (table) {
      assert.equal(index,0,path);
      assert.equal(options,undefined,path);
    } else {
      assert.equal(index,receivers.length,path);
      const year = yearInputs[index];
      const average = 31556952000000000n;
      assert.equal(args[0],epoch ? (BigInt(year)-1970n)*average+average/2n : year,path);
    }
    const obj = Reflect.construct(fn,args,target);
    assert.equal(Object.getPrototypeOf(obj),proto,path);
    assert.ok(!receivers.includes(obj),path);
    receivers.push(obj);
    return obj;
  }});
  ctx.Temporal[family] = construct;
  if (table) {
    const proxy = new Proxy(ctx.Proxy,{construct(fn,args,target) {
      assert.equal(target,proxy,path);
      assert.equal(receivers.length,count,path);
      assert.equal(options,undefined,path);
      assert.deepEqual(Reflect.ownKeys(args[0]),[],path);
      assert.deepEqual(Reflect.ownKeys(args[1]),["get"],path);
      wrap(args[1],"get",(...a)=>{ reads++; return Reflect.apply(...a); });
      options = Reflect.construct(fn,args,target);
      return options;
    }});
    ctx.Proxy = proxy;
  }
  wrap(proto,method,(fn,self,args)=>{
    const withArgument = table && index % 2 === 1;
    assert.equal(self,receivers[table ? Math.floor(index/2) : index],path);
    assert.equal(args.length,withArgument ? 1 : 0,path);
    if (withArgument) assert.equal(args[0],options,path);
    assert.equal(pending,undefined,path);
    pending = Reflect.apply(fn,self,args);
    assert.equal(typeof pending,"string",path);
    return pending;
  });
  wrap(ctx.assert,"sameValue",(fn,self,args)=>{
    assert.equal(self,ctx.assert,path);
    assert.equal(typeof pending,"string",path);
    assert.equal(args[0],pending,path);
    assert.equal(args[1],pending,path);
    pending = undefined;
    index++;
    return Reflect.apply(fn,self,args);
  });
  script.runInContext(ctx,{timeout:1000});
  assert.equal(table,options !== undefined,path);
  assert.equal(receivers.length,count,path);
  assert.equal(index,table ? 2*count : count,path);
  assert.equal(pending,undefined,path);
  assert.equal(reads,0,path);
}
