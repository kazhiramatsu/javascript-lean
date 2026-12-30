import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { Script } from "node:vm";
import { bindings, makeObserver, noFailure } from "./try-flow.mjs";
import { select } from "./function-checked.mjs";

const cases = new Map([
  ["test/language/statements/class/definition/class-method-returns-promise.js",{"sha256":"bb86de432919fd2e531f4b6434fe8c15ecaae98f4e7abc0492758d67acef8bca","kind":"bare","probes":1,"profile":"classPromise"}],
  ["test/language/statements/class/definition/methods-async-super-call-body.js",{"sha256":"10eb577e081498c7c60b20435ae6cd44720d4cb8827bb1287007daa9a8084339","kind":"body","probes":1,"profile":"asyncClassSuper"}],
  ["test/language/statements/class/definition/methods-async-super-call-param.js",{"sha256":"1d29043c378086894003edd2be129ac3e4f85af5732576353ca6589fd0e45eaa","kind":"parameter","probes":1,"profile":"asyncClassSuper"}],
]);

const bare = select(cases,"classPromise");
const inherited = select(cases,"asyncClassSuper");

export function asyncClassSuperMetadata(row,profile,source) {
  if (profile !== "asyncClassSuper") return null;
  const item = inherited.get(row.path);
  assert.ok(item,row.path);
  assert.equal(item.profile,profile,row.path);
  assert.equal(row.sha256,item.sha256,row.path);
  assert.equal(createHash("sha256").update(source).digest("hex"),item.sha256,row.path);
  assert.deepEqual(row.modes,["sloppy","strict"],row.path);
  assert.deepEqual(row.flags,["async"],row.path);
  assert.deepEqual(row.includes,[],row.path);
  return item;
}

function capture(ctx,path) {
  const read = name => new Script(name,{filename:"observe-async-method.js"})
    .runInContext(ctx,{timeout:1000});
  const [root,fn,asyncProto,promiseProto] =
    read("[Object.prototype, Function.prototype, Object.getPrototypeOf(async function(){}), Promise.prototype]");
  function inspect(name,base) {
    const ctor = read(name);
    assert.equal(Object.hasOwn(ctx,name),false,path);
    assert.equal(ctor.name,name,path);
    assert.equal(ctor.length,0,path);
    assert.equal(Object.getPrototypeOf(ctor),base ?? fn,path);
    assert.equal(Object.getPrototypeOf(ctor.prototype),base?.prototype ?? root,path);
    const d = Object.getOwnPropertyDescriptor(ctor.prototype,"method");
    assert.ok(d,path);
    assert.equal(d.writable,true,path);
    assert.equal(d.enumerable,false,path);
    assert.equal(d.configurable,true,path);
    assert.equal(typeof d.value,"function",path);
    assert.equal(d.value.name,"method",path);
    assert.equal(d.value.length,0,path);
    assert.equal(Object.getPrototypeOf(d.value),asyncProto,path);
    assert.equal(Object.hasOwn(d.value,"prototype"),false,path);
    return ctor;
  }
  return {inspect,promiseProto};
}

function sync(ctx,{path},mode,{probes}) {
  const finish = noFailure(ctx,path);
  const {inspect,promiseProto} = capture(ctx,path);
  let seen = 0, first;
  ctx.assert = new Proxy(ctx.assert,{
    apply(fn,receiver,args) {
      assert.equal(++seen,1,path);
      assert.equal(args.length,2,path);
      assert.equal(args[0],true,path);
      assert.equal(typeof args[1],"string",path);
      first = ctx.p;
      assert.equal(Object.getPrototypeOf(first),promiseProto,path);
      return Reflect.apply(fn,receiver,args);
    }
  });
  return result => {
    finish();
    assert.equal(seen,probes,path);
    assert.equal(result,undefined,path);
    bindings(ctx,path,["p"],new Map([["p",first]]));
    inspect("Foo");
  };
}
export const classPromise = makeObserver(bare,sync);

// The second execution watches just the explicit then. Direct native
// await does not read the user-visible then property. No jobs are added.
export function monitorAsyncClassSuper(ctx,path) {
  const {probes} = inherited.get(path);
  const {inspect,promiseProto} = capture(ctx,path);
  const events = [];
  let outer, chained, instance;
  ctx.$DONE = new Proxy(ctx.$DONE,{
    apply(fn,receiver,args) {
      assert.equal(args.length,1,path);
      assert.equal(args[0],undefined,path);
      events.push("done");
      return Reflect.apply(fn,receiver,args);
    }
  });
  ctx.assert.sameValue = new Proxy(ctx.assert.sameValue,{
    apply(fn,receiver,args) {
      assert.equal(args.length,2,path);
      assert.equal(args[0],"sup",path);
      assert.equal(args[1],"sup",path);
      assert.equal(instance,ctx.child,path);
      events.push("compare");
      return Reflect.apply(fn,receiver,args);
    }
  });
  promiseProto.then = new Proxy(promiseProto.then,{
    apply(fn,receiver,args) {
      assert.equal(events.length,0,path);
      assert.equal(Object.getPrototypeOf(receiver),promiseProto,path);
      assert.equal(args.length,2,path);
      assert.equal(args[0],ctx.$DONE,path);
      assert.equal(args[1],ctx.$DONE,path);
      events.push("then");
      instance = ctx.child;
      outer = receiver;
      chained = Reflect.apply(fn,receiver,args);
      assert.equal(Object.getPrototypeOf(chained),promiseProto,path);
      assert.notEqual(chained,outer,path);
      return chained;
    }
  });
  return result => {
    assert.equal(probes,1,path);
    assert.deepEqual(events,["then","compare","done"],path);
    assert.equal(result,chained,path);
    assert.equal(instance,ctx.child,path);
    const a = inspect("A");
    const b = inspect("B",a);
    assert.notEqual(a.prototype.method,b.prototype.method,path);
    assert.equal(Object.getPrototypeOf(instance),b.prototype,path);
    assert.equal(Reflect.ownKeys(instance).length,0,path);
  };
}
