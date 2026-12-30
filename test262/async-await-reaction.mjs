import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { Script } from "node:vm";

const cases = new Map([
  ["test/language/expressions/await/await-awaits-thenable-not-callable.js",{"sha256":"c9aa1f5be8853b8ff44ca41de7bd9471ad99816a7892e7b891bc7e80321eac05","kind":"inert","probes":1,"profile":"asyncAwaitReaction"}],
  ["test/language/expressions/await/await-awaits-thenables-that-throw.js",{"sha256":"cac50765ba3051210a58fd361944c0f90bc7e398d3e40cd523af81b1b3f7ee52","kind":"raise","probes":2,"profile":"asyncAwaitReaction"}],
  ["test/language/expressions/await/await-awaits-thenables.js",{"sha256":"fb33e8941badd5ddec2448a635d58a47170667b7fee585573d8b67ba3fa675af","kind":"deliver","probes":1,"profile":"asyncAwaitReaction"}],
  ["test/language/expressions/await/await-throws-rejections.js",{"sha256":"b3a9508f74ef11284cbe5a47ee73f6d6d91ffe2b6764f628ed8e4cfbb827b542","kind":"reject","probes":2,"profile":"asyncAwaitReaction"}],
  ["test/language/expressions/await/syntax-await-has-UnaryExpression-with-MultiplicativeExpression.js",{"sha256":"001fbe23a49650b2a7006a91533e3d4b4b4af2b9d1165d7b766396b6c53d4149","kind":"product","probes":1,"profile":"asyncAwaitReaction"}],
  ["test/language/expressions/await/syntax-await-has-UnaryExpression.js",{"sha256":"35ca492d222b536ec1b30d7c0b50500883ba391d92603948b2dd563b6d2afe19","kind":"postfix","probes":2,"profile":"asyncAwaitReaction"}],
  ["test/language/expressions/await/syntax-await-in-ConditionalExpression.js",{"sha256":"5901412f06943f9898fa65ae6fc2f65f3e4357eb137502bae8d332cf321678f7","kind":"or","probes":1,"profile":"asyncAwaitReaction"}],
]);

export function asyncAwaitReactionMetadata(row,profile,source) {
  if (profile !== "asyncAwaitReaction") return null;
  const item = cases.get(row.path);
  assert.ok(item,row.path);
  assert.equal(row.sha256,item.sha256,row.path);
  assert.equal(createHash("sha256").update(source).digest("hex"),item.sha256,row.path);
  assert.deepEqual(row.modes,["sloppy","strict"],row.path);
  assert.deepEqual(row.flags,["async"],row.path);
  assert.deepEqual(row.includes,["asyncHelpers.js"],row.path);
  return item;
}


// This observer is installed only for the separate inspection drain.
// No promise reaction is inserted by a host callback.
export function monitorAsyncAwaitReaction(ctx,path) {
  const {kind,probes} = cases.get(path);
  const [P,objectProto,asyncProto] = new Script(
    "[Promise,Object.prototype,Object.getPrototypeOf(async function(){})]",
    {filename:"inspect-await-reaction.js"}
  ).runInContext(ctx,{timeout:1000});
  const throws = kind === "raise" || kind === "reject";
  const deferred = kind === "deliver" || kind === "raise";
  const native = kind === "product" || kind === "reject";
  const events = [];
  let error, waiting, helper;
  function trap(obj,name,apply) {
    obj[name] = new Proxy(obj[name],{apply});
  }
  function plain(o) {
    assert.equal(Object.getPrototypeOf(o),objectProto,path);
    assert.equal(Reflect.ownKeys(o).length,0,path);
  }
  function wrappedThen(fn,receiver,args) {
    assert.equal(receiver,ctx.thenable,path);
    assert.equal(args.length,2,path);
    assert.equal(typeof args[0],"function",path);
    assert.equal(typeof args[1],"function",path);
    assert.notEqual(args[0],args[1],path);
    events.push("then");
    const monitored = args.map((f,i) => new Proxy(f,{
      apply(resolve,base,values) {
        assert.equal(kind,"deliver",path);
        assert.equal(i,0,path);
        assert.equal(values.length,1,path);
        assert.equal(values[0],42,path);
        events.push("fulfill");
        const out = Reflect.apply(resolve,base,values);
        assert.equal(out,undefined,path);
        return out;
      }
    }));
    if (kind === "raise") {
      try { Reflect.apply(fn,receiver,monitored); }
      catch (reason) {
        assert.equal(reason,error,path);
        events.push("throw");
        throw reason;
      }
      assert.fail(path);
    }
    const out = Reflect.apply(fn,receiver,monitored);
    assert.equal(out,undefined,path);
    return out;
  }
  for (const op of ["resolve","reject"]) {
    trap(P,op,(fn,receiver,args) => {
      assert.ok(native,path);
      assert.equal(op,throws ? "reject" : "resolve",path);
      assert.equal(receiver,P,path);
      assert.equal(args.length,1,path);
      if (throws) {
        error = args[0];
        plain(error);
      } else assert.equal(args[0],2,path);
      events.push(op);
      waiting = Reflect.apply(fn,receiver,args);
      assert.equal(Object.getPrototypeOf(waiting),P.prototype,path);
      return waiting;
    });
  }
  trap(P.prototype,"then",(fn,receiver,args) => {
    // asyncTest subscribes once. Await itself must never call this method.
    assert.equal(Object.getPrototypeOf(receiver),P.prototype,path);
    assert.notEqual(receiver,waiting,path);
    assert.equal(args.length,2,path);
    for (const callback of args) assert.equal(typeof callback,"function",path);
    events.push("subscribe");
    helper = Reflect.apply(fn,receiver,args);
    assert.notEqual(helper,receiver,path);
    assert.notEqual(helper,waiting,path);
    assert.equal(Object.getPrototypeOf(helper),P.prototype,path);
    return helper;
  });
  trap(ctx,"asyncTest",(fn,receiver,args) => {
    events.push("enter");
    assert.equal(args.length,1,path);
    assert.equal(args[0],ctx.foo,path);
    assert.equal(Object.getPrototypeOf(args[0]),asyncProto,path);
    if (deferred) {
      assert.equal(Object.getPrototypeOf(ctx.thenable),objectProto,path);
      const d = Object.getOwnPropertyDescriptor(ctx.thenable,"then");
      assert.equal(typeof d.value,"function",path);
      assert.equal(d.value.length,2,path);
      if (throws) {
        error = ctx.error;
        plain(error);
        assert.notEqual(error,ctx.thenable,path);
      }
      trap(ctx.thenable,"then",wrappedThen);
    }
    const out = Reflect.apply(fn,receiver,args);
    assert.equal(out,undefined,path);
    events.push("returned");
    return out;
  });
  let comparisons = 0;
  trap(ctx.assert,"sameValue",(fn,receiver,args) => {
    assert.equal(args.length,2,path);
    assert.equal(args[0],args[1],path);
    const value = args[0];
    switch (kind) {
      case "inert":
        assert.equal(Object.getPrototypeOf(value),objectProto,path);
        assert.deepEqual(Object.getOwnPropertyDescriptor(value,"then"),
          {value:42,writable:true,enumerable:true,configurable:true},path);
        break;
      case "raise":
      case "reject": assert.equal(value,error,path); break;
      case "deliver": assert.equal(value,42,path); break;
      case "product": assert.equal(value,4,path); break;
      case "postfix": assert.equal(value,comparisons+1,path); break;
      case "or": assert.equal(value,"initial value",path); break;
      default: assert.fail(path);
    }
    comparisons++;
    events.push("same");
    const out = Reflect.apply(fn,receiver,args);
    assert.equal(out,undefined,path);
    return out;
  });
  trap(ctx,"assert",(fn,receiver,args) => {
    assert.ok(throws,path);
    assert.equal(args.length,1,path);
    assert.equal(args[0],true,path);
    events.push("caught");
    comparisons++;
    return Reflect.apply(fn,receiver,args);
  });
  trap(ctx,"$DONE",(fn,receiver,args) => {
    assert.equal(args.length,0,path);
    events.push("done");
    return Reflect.apply(fn,receiver,args);
  });
  return result => {
    assert.equal(result,undefined,path);
    assert.equal(comparisons,probes,path);
    const expected = ["enter"];
    if (native) expected.push(throws ? "reject" : "resolve");
    expected.push("subscribe","returned");
    if (deferred) expected.push("then",throws ? "throw" : "fulfill");
    expected.push("same");
    if (throws) expected.push("caught");
    if (kind === "postfix") expected.push("same");
    expected.push("done");
    assert.deepEqual(events,expected,path);
  };
}
