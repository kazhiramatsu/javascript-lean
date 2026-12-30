import assert from "node:assert/strict";
import { Script } from "node:vm";
import { wrapUnitMethod as wrap } from "./temporal-unit-order.mjs";

const route = /^test\/built-ins\/Temporal\/(Instant|PlainDate|PlainDateTime|PlainTime|ZonedDateTime)\/(prototype\/)?(from|compare|equals|since|until)\/argument-string-invalid\.js$/;
export function rejectStringsSite(path) {
  const hit = route.exec(path);
  if (!hit) return;
  const [,family,proto,method] = hit;
  if (!!proto !== ["equals","since","until"].includes(method)) return;
  if (method !== "from" && !["Instant","PlainDate"].includes(family)) return;
  const features = ["Temporal"];
  if (family !== "PlainDateTime" && family !== "ZonedDateTime") features.push("arrow-function");
  return {profile:"temporalRejectStrings",family,method,features};
}

// Recover the actual source array from the realm's lexical environment
// and compare both operand orders with every visited element.
export function observeRejectStrings({path},script,ctx) {
  const { family, method } = rejectStringsSite(path);
  const ctor = ctx.Temporal[family], proto = ctor.prototype;
  const member = !["from","compare"].includes(method), pair = method === "compare";
  const visited = [], errors = new Set();
  let instance, pending = false, count = 0;
  wrap(ctx.assert,"throws",(fn,self,args)=>{
    assert.equal(self,ctx.assert,path);
    assert.equal(args[0],ctx.RangeError,path);
    assert.equal(pending,false,path);
    pending = true;
    const result = Reflect.apply(fn,self,args);
    assert.equal(pending,false,path);
    count++;
    return result;
  });
  wrap(member ? proto : ctor,method,(fn,self,args)=>{
    assert.equal(pending,true,path);
    assert.equal(args.length,pair ? 2 : 1,path);
    if (!member) assert.equal(self,ctor,path);
    const input = pair ? visited.length % 2 : 0;
    if (pair || member) {
      const fixture = pair ? args[1-input] : self;
      assert.equal(Object.getPrototypeOf(fixture),proto,path);
      instance ??= fixture;
      assert.equal(instance,fixture,path);
    }
    assert.equal(typeof args[input],"string",path);
    try { Reflect.apply(fn,self,args); }
    catch (err) {
      assert.equal(Object.getPrototypeOf(err),ctx.RangeError.prototype,path);
      assert.equal(err.constructor,ctx.RangeError,path);
      assert.ok(!errors.has(err),path);
      errors.add(err);
      visited.push(args[input]);
      pending = false;
      throw err;
    }
    assert.fail("expected RangeError in "+path);
  });
  script.runInContext(ctx,{timeout:1000});
  const original = new Script("invalidStrings").runInContext(ctx,{timeout:1000});
  assert.ok(Array.isArray(original) && original.length > 0,path);
  assert.equal(count,original.length * (pair ? 2 : 1),path);
  assert.deepEqual(visited,Array.from(original).flatMap(x=>pair ? [x,x] : [x]),path);
}
