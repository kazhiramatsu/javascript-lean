// Include this observer only for the pinned generated noStrict async
// forbidden-ext Scripts. Other async profiles use the original job runner.
import assert from "node:assert/strict";
import { Script } from "node:vm";
import { types } from "node:util";

const directKeys = new Map([
  ["direct-access-prop-arguments.js","arguments"],
  ["direct-access-prop-caller.js","caller"],
]);
const changes = new Map([
  ["indirect-access-own-prop-caller-get.js","get"],
  ["indirect-access-own-prop-caller-value.js","value"],
  ["indirect-access-prop-caller.js","leave"],
]);

function pattern(path) {
  const name = path.split("/").at(-1).split("-forbidden-ext-").at(-1);
  const direct = directKeys.get(name);
  const change = changes.get(name);
  assert.ok(path.includes("/forbidden-ext/") && (direct || change),path);
  assert.ok(path.includes(direct ? "/b1/" : "/b2/"),path);
  return { direct,change };
}

export function forbiddenMetadata(row) {
  pattern(row.path);
  assert.deepEqual([row.phase,row.type,row.flags,row.modes],
    ["positive",null,["generated","noStrict","async"],["sloppy"]],row.path);
  assert.deepEqual(row.includes,[],row.path);
  assert.deepEqual(row.harness,["assert.js","sta.js","doneprintHandle.js"],row.path);
  assert.ok(row.features.includes("arrow-function"),row.path);
  assert.ok(row.features.includes("async-functions") || row.features.includes("async-iteration"),row.path);
}

const timeout = { timeout:1000 };
const intrinsics = new Script(`({
  O:Object, P:Promise.prototype, F:Function.prototype, errorProto:TypeError.prototype,
  asyncFunction:Object.getPrototypeOf(async function(){}),
  asyncGenerator:Object.getPrototypeOf(async function*(){})
})`,{ filename:"forbidden-intrinsics.js" });

// Only these fixed probes can run after the Script, in the same realm.
// The class declaration binding can be global lexical, not a property.
const binding = new Script("f");
const objectMethod = new Script("obj.method");
const staticMethod = new Script("C.method");
const instanceMethod = new Script("C.prototype.method");

function target(path) {
  if (path.includes("/class/")) return path.includes("-method-static/") ? staticMethod : instanceMethod;
  if (path.includes("/object/")) return objectMethod;
  return binding;
}

export function monitorForbidden(ctx,path) {
  const { direct,change } = pattern(path);
  const { O,P,F,errorProto,asyncFunction,asyncGenerator } = intrinsics.runInContext(ctx,timeout);
  const records = [];
  const observe = (object,key,include) => {
    const native = object[key];
    assert.equal(typeof native,"function",path);
    object[key] = new Proxy(native,{
      apply(fn,self,args) {
        const result = Reflect.apply(fn,self,args);
        if (include(self,args)) records.push({ key,self,args,result,count:ctx.callCount });
        return result;
      },
    });
  };
  // These transparent wrappers leave the helper, its property and both
  // accessors untouched. The host's Object methods remain unmodified.
  const legacy = (_,args) => args[1] === "caller" && typeof args[0] === "function";
  observe(O,"getOwnPropertyDescriptor",legacy);
  observe(O,"defineProperty",legacy);
  observe(O.prototype,"hasOwnProperty",(receiver,args) =>
    typeof receiver === "function" && ["caller","arguments"].includes(args[0]));
  for (const key of ["sameValue","notSameValue"]) observe(ctx.assert,key,() => true);
  observe(ctx,"$DONE",() => true);

  return result => {
    assert.ok(types.isPromise(result),path);
    assert.equal(Object.getPrototypeOf(result),P,path);
    assert.equal(ctx.callCount,1,path);
    const active = target(path).runInContext(ctx,timeout);
    assert.equal(typeof active,"function",path);
    const generator = path.split("/").at(-1).includes("async-gen-");
    assert.equal(Object.getPrototypeOf(active),generator ? asyncGenerator : asyncFunction,path);
    for (const key of ["arguments","caller"]) {
      assert.equal(Object.hasOwn(active,key),false,path);
      const descriptor = Object.getOwnPropertyDescriptor(F,key);
      assert.equal(typeof descriptor.get,"function",path);
      // A read on the original receiver must hit the inherited poison.
      // Node may expose different function identities for get and set.
      // Neither the source nor the read invokes the setter.
      assert.equal(typeof descriptor.set,"function",path);
      assert.throws(() => Reflect.get(active,key),
        error => Object.getPrototypeOf(error) === errorProto,path);
      assert.equal(descriptor.enumerable,false,path);
      assert.equal(descriptor.configurable,true,path);
    }
    let offset = 0;
    function next(key,count) {
      const entry = records[offset++];
      assert.ok(entry,path+" missing "+key);
      assert.equal(entry.key,key,path);
      assert.equal(entry.count,count,path);
      return entry;
    }
    function checkSame(value,count) {
      const {args,result} = next("sameValue",count);
      assert.equal(args[0],value,path);
      assert.equal(args[1],value,path);
      assert.equal(result,undefined,path);
    }
    function checkOwn(receiver,key,present) {
      const entry = next("hasOwnProperty",0);
      assert.equal(entry.self,receiver,path);
      assert.equal(entry.args.length,1,path);
      assert.equal(entry.args[0],key,path);
      assert.equal(entry.result,present,path);
    }
    if (direct) {
      checkOwn(active,direct,false);
      checkSame(false,0);
    } else {
      const helper = ctx.inner;
      assert.equal(typeof helper,"function",path);
      assert.equal(Object.getPrototypeOf(helper),F,path);
      const queried = next("getOwnPropertyDescriptor",0);
      assert.equal(queried.args[0],helper,path);
      const before = queried.result;
      const present = before !== undefined;
      const edit = present && before.configurable && change !== "leave";
      const after = Object.getOwnPropertyDescriptor(helper,"caller");
      assert.equal(after !== undefined,present,path);
      if (present) assert.equal(after.configurable,before.configurable,path);
      if (edit) {
        const defined = next("defineProperty",0);
        assert.equal(defined.args[0],helper,path);
        assert.equal(defined.result,helper,path);
        assert.deepEqual(Reflect.ownKeys(defined.args[2]),[change],path);
        const value = defined.args[2][change];
        if (change === "get") assert.equal(typeof value,"function",path);
        else assert.equal(value,1,path);
        assert.equal(after[change],value,path);
      }
      checkOwn(helper,"caller",present);
      if (edit) checkSame(1,0);
      if (present) {
        // In this fresh realm the native legacy caller cannot synthesize
        // the freshly created sentinel Symbol. Require the identity check.
        const compared = next("notSameValue",0);
        assert.equal(compared.args[1],active,path);
        assert.notEqual(compared.args[0],active,path);
        assert.notEqual(compared.args[0],ctx.CALLER_OWN_PROPERTY_DOES_NOT_EXIST,path);
        if (edit) assert.equal(compared.args[0],1,path);
        assert.equal(compared.result,undefined,path);
      }
    }
    checkSame(1,1);
    const done = next("$DONE",1);
    assert.equal(done.args.length,1,path);
    assert.equal(done.args[0],undefined,path);
    assert.equal(done.result,undefined,path);
    assert.equal(offset,records.length,path+" additional operation");
  };
}
