import assert from "node:assert/strict";
import { types } from "node:util";
import { Script } from "node:vm";
import { sha256 } from "./inventory.mjs";

export const ermClosedSite = path => cases.has(path);

const cases = new Map([
  ["test/staging/explicit-resource-management/async-disposable-stack-adopt-on-disposed-stack.js",{"sha256":"a77d146ec4ec12cf759c128ce5f35f0bd49c35dd7f6ca69003d8b65cf5520222","kind":"adopt","probes":0,"profile":"asyncErmClosed"}],
  ["test/staging/explicit-resource-management/async-disposable-stack-defer-on-disposed-stack.js",{"sha256":"9c65fd5656aff08e512f9eb3c21e218c8432ec905bb03e0190fc81cffd63527a","kind":"defer","probes":0,"profile":"asyncErmClosed"}],
  ["test/staging/explicit-resource-management/async-disposable-stack-move-on-disposed-stack.js",{"sha256":"8fd512da6939e2de10b63f036d6cea39edead3c1ea0ab5804dc4cc60176f0d20","kind":"move","probes":0,"profile":"asyncErmClosed"}],
  ["test/staging/explicit-resource-management/async-disposable-stack-use-on-disposed-stack.js",{"sha256":"b6e0eecb181f31c1dd546646a00b757338b25758ede445124b29d69ed3bcb565","kind":"use","probes":0,"profile":"asyncErmClosed"}],
]);

export function ermClosedMetadata(row,profile,source) {
  if (profile !== "asyncErmClosed") return null;
  const {path} = row;
  const spec = cases.get(path);
  assert.ok(spec,path);
  assert.equal(row.phase,"positive",path);
  assert.equal(row.type,null,path);
  assert.equal(row.sha256,spec.sha256,path);
  assert.equal(sha256(source),spec.sha256,path);
  assert.deepEqual(row.modes,["sloppy","strict"],path);
  assert.deepEqual(row.flags,["async"],path);
  assert.deepEqual(row.includes,["asyncHelpers.js"],path);
  assert.deepEqual(row.harness,["assert.js","sta.js","doneprintHandle.js","asyncHelpers.js"],path);
  return spec;
}

// Installed only on the second pass in a fresh VM. All traps and callbacks
// belong to that realm. No extra reaction is registered on any promise.
const install = new Script(`
  (() => {
    const apply = Reflect.apply;
    const proto = AsyncDisposableStack.prototype;
    const get = Object.getOwnPropertyDescriptor(proto,"disposed").get;
    const events = [], calls = [], reactions = [];
    const state = {events, calls, reactions, Ref:ReferenceError, key:Symbol.asyncDispose};
    const wrap = (obj,key,trap) => { obj[key] = new Proxy(obj[key],{apply:trap}); };
    wrap(globalThis,"asyncTest",(fn,x,args) => {
      state.testArity = args.length;
      wrap(args,0,(inner,y,vs) => state.test = apply(inner,y,vs));
      return apply(fn,x,args);
    });
    wrap(assert,"throwsAsync",(fn,x,args) => {
      events.push("expect");
      state.expected = args[0];
      state.message = args[2];
      state.helperArity = args.length;
      wrap(args,1,(inner,y,vs) => state.body = apply(inner,y,vs));
      return state.helper = apply(fn,x,args);
    });
    wrap(proto,"disposeAsync",(fn,x,args) => {
      events.push("dispose");
      state.owner = x;
      state.disposeCount = args.length;
      state.wasClosed = apply(get,x,[]);
      const promise = apply(fn,x,args);
      state.closed = apply(get,x,[]);
      return state.disposal = promise;
    });
    for (const key of ["move","adopt","use","defer"]) wrap(proto,key,(fn,x,args) => {
      events.push(key);
      state.args = args;
      state.receiver = x;
      state.before = apply(get,x,[]);
      try { return apply(fn,x,args); }
      catch (e) { state.error = e; throw e; }
      finally { state.after = apply(get,x,[]); }
    });
    wrap(Promise.prototype,"then",(fn,x,args) => {
      const i = calls.length;
      const slot = {input:x, arity:args.length};
      calls.push(slot);
      events.push("then"+i);
      for (let j = 0; j < 2; ++j) wrap(args,j,(inner,y,vs) => {
        reactions.push({i,j,vs});
        events.push("run"+i+"."+j);
        return apply(inner,y,vs);
      });
      return slot.output = apply(fn,x,args);
    });
    wrap(globalThis,"$DONE",(fn,x,args) => {
      events.push("done");
      return apply(fn,x,args);
    });
    return state;
  })()
`,{filename:"inspect-erm-closed.js"});

export function monitorErmClosed(ctx,path) {
  const {kind} = cases.get(path);
  const s = install.runInContext(ctx,{timeout:1000});
  return result => {
    assert.equal(result,undefined,path);
    assert.deepEqual([...s.events],[
      "expect","dispose","then0","then1","then2",kind,"then3",
      "run0.1","run1.1","run3.0","run2.0","done",
    ],path);
    assert.equal(s.testArity,1,path);
    assert.equal(s.helperArity,3,path);
    assert.equal(s.expected,s.Ref,path);
    assert.equal(s.message,kind === "move" ? "Cannot move elements from a disposed stack!"
      : "Cannot add values to a disposed stack!",path);
    assert.equal(s.disposeCount,0,path);
    assert.equal(s.owner,s.receiver,path);
    assert.equal(s.wasClosed,false,path);
    for (const flag of [s.closed,s.before,s.after]) assert.equal(flag,true,path);
    assert.ok(types.isNativeError(s.error),path);
    assert.equal(Object.getPrototypeOf(s.error),s.Ref.prototype,path);
    assert.equal(s.error.constructor,s.Ref,path);
    const lengths = {move:0,use:1,defer:1,adopt:2};
    assert.equal(s.args.length,lengths[kind],path);
    if (kind === "adopt") {
      assert.equal(s.args[0],42,path);
      assert.equal(typeof s.args[1],"function",path);
      assert.equal(s.args[1].length,1,path);
    } else if (kind === "defer") {
      assert.equal(typeof s.args[0],"function",path);
      assert.equal(s.args[0].length,0,path);
    } else if (kind === "use") {
      assert.equal(s.args[0].value,1,path);
      assert.equal(typeof s.args[0][s.key],"function",path);
    }
    assert.equal(s.calls.length,4,path);
    const [body,bridge,observed,adopted] = s.calls;
    assert.equal(body.input,s.body,path);
    assert.equal(observed.input,s.test,path);
    assert.equal(adopted.input,bridge.output,path);
    const all = [s.test,s.helper,s.body,s.disposal,bridge.input,...s.calls.map(x => x.output)];
    assert.equal(new Set(all).size,all.length,path);
    for (const p of all) assert.ok(types.isPromise(p),path);
    for (const call of s.calls) assert.equal(call.arity,2,path);
    assert.equal(s.reactions.length,4,path);
    for (const {j,vs} of s.reactions) {
      assert.equal(vs.length,1,path);
      assert.equal(vs[0],j ? s.error : undefined,path);
    }
  };
}
