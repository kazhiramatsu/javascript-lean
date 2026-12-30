import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { Script } from "node:vm";

const cases = new Map([
  ["test/language/expressions/await/await-monkey-patched-promise.js",{"sha256":"7a31b5ce99755a36d7fc7cd132ee929ab31d6f7ec5b3871aecad9e995e5925c4","kind":"native","probes":1,"profile":"asyncAwaitOrder"}],
  ["test/language/expressions/await/await-non-promise-thenable.js",{"sha256":"b3f6151b884e95f5fe38bf000a3dcb668ef5db562df73ee09e47c54dcb76df7c","kind":"counter","probes":1,"profile":"asyncAwaitOrder"}],
  ["test/language/expressions/await/await-non-promise.js",{"sha256":"5207e3949a5a642a05262be4f347c3fd3638a0313162c08f5c61cd80a1228448","kind":"sync","probes":0,"profile":"asyncAwaitOrder"}],
]);

export function asyncAwaitOrderMetadata(row,profile,source) {
  if (profile !== "asyncAwaitOrder") return null;
  const item = cases.get(row.path);
  assert.ok(item,row.path);
  assert.equal(row.sha256,item.sha256,row.path);
  assert.equal(createHash("sha256").update(source).digest("hex"),item.sha256,row.path);
  assert.deepEqual(row.modes,["sloppy","strict"],row.path);
  assert.deepEqual(row.flags,["async"],row.path);
  assert.deepEqual(row.includes,["compareArray.js"],row.path);
  return item;
}



const actuals = {
  native: ["Promise: 1","Await: 42","Promise: 2"],
  counter: ["Promise: 1","Promise: 2","Await: 1","Promise: 3","Promise: 4","Await: 2"],
  sync: ["Await: 1","Promise: 1","Promise: 2"]
};

function dense(array,expected,proto,path) {
  assert.ok(Array.isArray(array),path);
  assert.equal(Object.getPrototypeOf(array),proto,path);
  assert.equal(array.length,expected.length,path);
  for (let i=0;i<expected.length;i++) {
    assert.deepEqual(Object.getOwnPropertyDescriptor(array,String(i)),
      {value:expected[i],writable:true,enumerable:true,configurable:true},path);
  }
}

// Only the second execution installs proxies. They forward directly
// without wrapping reactions, resolving extra promises or querying
// lexical variables during the job sequence.
export function monitorAsyncAwaitOrder(ctx,path) {
  const {kind,probes} = cases.get(path);
  const expected = actuals[kind];
  const other = kind === "counter" ? 3 : 1;
  const calls = kind === "counter" ? 2 : 0;
  const read = text => new Script(text,{filename:"inspect-await-order.js"})
    .runInContext(ctx,{timeout:1000});
  const [arrayProto,promiseProto,objectProto] =
    read("[Array.prototype,Promise.prototype,Object.prototype]");
  const done = ctx.$DONE;
  let actual, reference;
  const pushed = [], chain = [], results = [], events = [];
  function trap(obj,name,apply) {
    obj[name] = new Proxy(obj[name],{apply});
  }
  trap(arrayProto,"push",(fn,receiver,args) => {
    // Only the observed array uses the two message prefixes.
    if (receiver !== actual && !(args.length && typeof args[0] === "string" &&
        /^(?:Await|Promise): /.test(args[0]))) return Reflect.apply(fn,receiver,args);
    if (!actual) actual = receiver;
    assert.equal(receiver,actual,path);
    assert.equal(args.length,1,path);
    assert.equal(args[0],expected[pushed.length],path);
    assert.equal(receiver.length,pushed.length,path);
    const result = Reflect.apply(fn,receiver,args);
    pushed.push(args[0]);
    events.push(args[0]);
    assert.equal(result,pushed.length,path);
    return result;
  });
  trap(ctx,"$DONE",(fn,receiver,args) => {
    assert.equal(args.length,1,path);
    assert.equal(args[0],undefined,path);
    events.push("done");
    return Reflect.apply(fn,receiver,args);
  });
  trap(promiseProto,"then",(fn,receiver,args) => {
    const i = chain.length;
    assert.ok(i < other+2,path);
    assert.equal(Object.getPrototypeOf(receiver),promiseProto,path);
    if (i === 0) {
      assert.equal(args.length,1,path);
      assert.equal(args[0],ctx.checkAssertions,path);
      assert.equal(pushed.length,kind === "sync" ? 1 : 0,path);
    } else if (i === 1) {
      assert.equal(args.length,2,path);
      assert.equal(args[0],ctx.$DONE,path);
      assert.equal(args[1],ctx.$DONE,path);
      assert.equal(receiver,results[0],path);
    } else {
      assert.equal(args.length,1,path);
      assert.equal(typeof args[0],"function",path);
      assert.equal(pushed.length,kind === "sync" ? 2 : 1,path);
      if (i === 2) assert.ok(!chain.includes(receiver) && !results.includes(receiver),path);
      else assert.equal(receiver,results[i-1],path);
    }
    events.push("on"+i);
    chain.push(receiver);
    const result = Reflect.apply(fn,receiver,args);
    assert.equal(Object.getPrototypeOf(result),promiseProto,path);
    assert.ok(!chain.includes(result) && !results.includes(result),path);
    results.push(result);
    return result;
  });
  trap(ctx.assert,"compareArray",(fn,receiver,args) => {
    assert.equal(args.length,3,path);
    assert.equal(args[0],actual,path);
    assert.notEqual(args[1],actual,path);
    reference = args[1];
    dense(actual,expected,arrayProto,path);
    dense(reference,expected,arrayProto,path);
    assert.equal(args[2],"Async/await and promises should be interleaved",path);
    const value = Reflect.apply(fn,receiver,args);
    assert.equal(value,undefined,path);
    events.push("array");
    return value;
  });
  trap(ctx.assert,"sameValue",(fn,receiver,args) => {
    assert.ok(probes,path);
    assert.equal(args.length,3,path);
    assert.equal(args[0],calls,path);
    assert.equal(args[1],calls,path);
    assert.equal(args[2],kind === "native" ?
      'Monkey-patched "then" on native promises should not be called.' :
      '"then" on non-native promises should be called.',path);
    const value = Reflect.apply(fn,receiver,args);
    assert.equal(value,undefined,path);
    events.push("count");
    return value;
  });
  return result => {
    assert.equal(chain.length,other+2,path);
    assert.equal(result,results[other+1],path);
    assert.notEqual(ctx.$DONE,done,path);
    const sequence = kind === "sync" ? ["Await: 1"] : [];
    sequence.push("on0","on1","Promise: 1");
    for (let i=0;i<other;i++) sequence.push("on"+(i+2));
    sequence.push(...expected.slice(kind === "sync" ? 2 : 1),"array");
    if (probes) sequence.push("count");
    sequence.push("done");
    assert.deepEqual(events,sequence,path);
    assert.deepEqual(pushed,expected,path);
    assert.equal(read("actual"),actual,path);
    assert.equal(read("expected"),reference,path);
    dense(actual,expected,arrayProto,path);
    dense(reference,expected,arrayProto,path);
    if (probes) {
      assert.equal(read("thenCallCount"),calls,path);
      const target = read("patched");
      assert.equal(Object.getPrototypeOf(target),kind === "native" ? promiseProto : objectProto,path);
      const descriptor = Object.getOwnPropertyDescriptor(target,"then");
      assert.equal(typeof descriptor.value,"function",path);
      assert.equal(descriptor.value.length,kind === "native" ? 0 : 2,path);
      assert.equal(descriptor.writable,true,path);
      assert.equal(descriptor.configurable,true,path);
      assert.equal(descriptor.enumerable,true,path);
      assert.notEqual(descriptor.value,promiseProto.then,path);
      assert.ok(!chain.includes(target) && !results.includes(target),path);
    }
  };
}
