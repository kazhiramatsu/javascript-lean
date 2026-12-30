import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { Script } from "node:vm";

const cases = new Map([
  ["test/language/expressions/new.target/unary-expr.js",{"sha256":"fe3e646f8626a844aefb51af2078c73f49c5a30eebcee44893d7ad6d7b9b7e9e","kind":"ops","probes":9,"profile":"asyncTargetUnary"}],
]);


export function asyncTargetUnaryMetadata(row,profile,source) {
  if (profile !== "asyncTargetUnary") return null;
  const item = cases.get(row.path);
  assert.ok(item,row.path);
  assert.equal(row.sha256,item.sha256,row.path);
  assert.equal(createHash("sha256").update(source).digest("hex"),item.sha256,row.path);
  assert.deepEqual(row.modes,["sloppy","strict"],row.path);
  assert.deepEqual(row.flags,["async"],row.path);
  assert.deepEqual(row.includes,["asyncHelpers.js"],row.path);
  return item;
}

// Only the independent inspection realm changes its built-ins. The first
// pass must finish with the unmodified helper and the same nine checks.
export function monitorAsyncTargetUnary(ctx,path) {
  const [objectProto,functionProto,asyncProto] = new Script(
    "[Object.prototype, Function.prototype, Object.getPrototypeOf(async function(){})]",
    {filename:"inspect-target-prototypes.js"}
  ).runInContext(ctx,{timeout:1000});
  const expected = [true,undefined,"function",NaN,NaN,-1,true,true,undefined];
  let seen = 0, entered = false, returned = false, done = 0, pending;
  const numeric = [];
  const trap = (obj,key,inspect) => {
    obj[key] = new Proxy(obj[key],{apply:inspect});
  };
  trap(objectProto,"valueOf",(fn,receiver,args) => {
    if (typeof receiver !== "function") return Reflect.apply(fn,receiver,args);
    assert.equal(seen,numeric.length === 0 ? 3 : 5,path);
    assert.equal(args.length,0,path);
    assert.equal(pending,undefined,path);
    assert.equal(Object.getPrototypeOf(receiver),functionProto,path);
    assert.ok(!numeric.includes(receiver),path);
    pending = receiver;
    const value = Reflect.apply(fn,receiver,args);
    assert.equal(value,receiver,path);
    return value;
  });
  trap(functionProto,"toString",(fn,receiver,args) => {
    assert.equal(receiver,pending,path);
    assert.equal(args.length,0,path);
    const value = Reflect.apply(fn,receiver,args);
    assert.equal(typeof value,"string",path);
    assert.ok(["f","/","<","--","#"].some(prefix => value.trimStart().startsWith(prefix)),path);
    assert.ok(Number.isNaN(Number(value)),path);
    numeric.push(pending);
    pending = undefined;
    return value;
  });
  trap(ctx.assert,"sameValue",(fn,receiver,args) => {
    assert.ok(seen < expected.length,path);
    assert.equal(entered,seen === 8,path);
    assert.equal(returned,seen === 8,path);
    assert.equal(pending,undefined,path);
    assert.equal(numeric.length,seen < 3 ? 0 : seen < 5 ? 1 : 2,path);
    assert.equal(args.length,2,path);
    assert.equal(args[0],expected[seen],path);
    assert.equal(args[1],expected[seen],path);
    seen++;
    return Reflect.apply(fn,receiver,args);
  });
  trap(ctx,"asyncTest",(fn,receiver,args) => {
    assert.equal(entered,false,path);
    assert.equal(seen,8,path);
    assert.equal(args.length,1,path);
    assert.equal(Object.getPrototypeOf(args[0]),asyncProto,path);
    entered = true;
    const value = Reflect.apply(fn,receiver,args);
    assert.equal(value,undefined,path);
    assert.equal(seen,8,path);
    returned = true;
    return value;
  });
  trap(ctx,"$DONE",(fn,receiver,args) => {
    assert.equal(++done,1,path);
    assert.equal(returned,true,path);
    assert.equal(seen,expected.length,path);
    assert.equal(args.length,0,path);
    return Reflect.apply(fn,receiver,args);
  });
  return result => {
    assert.equal(result,undefined,path);
    assert.equal(seen,expected.length,path);
    assert.equal(done,1,path);
    assert.equal(numeric.length,2,path);
    assert.equal(pending,undefined,path);
  };
}
