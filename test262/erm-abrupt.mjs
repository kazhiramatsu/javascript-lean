import assert from "node:assert/strict";
import { types } from "node:util";
import { Script } from "node:vm";
import { sha256 } from "./inventory.mjs";

export const ermAbruptSite = path => cases.has(path);

const cases = new Map([
  ["test/staging/explicit-resource-management/await-using-dispose-method-throws-after-await.js",{"sha256":"0677e2c618f09cd050f1f42ebeeb7152d97f7f29ad30e58d54c2d37ff43bff3f","kind":"delayed","probes":0,"profile":"asyncErmAbrupt","delay":"later","message":"Symbol.asyncDispose is throwing!","error":"Symbol.asyncDispose is throwing!"}],
  ["test/staging/explicit-resource-management/await-using-dispose-method-throws.js",{"sha256":"1e193e83b015716d320996f7958ca3539def74d016e137d808fea1309764bc46","kind":"direct","probes":0,"profile":"asyncErmAbrupt","delay":"now","message":"Symbol.asyncDispose is throwing!","error":"Symbol.asyncDispose is throwing!"}],
  ["test/staging/explicit-resource-management/await-using-mixed-async-throws.js",{"sha256":"a94c8133175fb02a368cb1ee73622bd03fbe130685a86ed97fd1dd76552bcc15","kind":"mixedAsync","probes":0,"profile":"asyncErmAbrupt","delay":"now","message":"Symbol.asyncDispose is throwing!","error":"Symbol.asyncDispose is throwing!"}],
  ["test/staging/explicit-resource-management/await-using-mixed-sync-throws.js",{"sha256":"47a5940950ccc639d91062e4de55832a70f732b7007772f0453c57a49c739b8d","kind":"mixedSync","probes":0,"profile":"asyncErmAbrupt","delay":"once","message":"Symbol.dispose is throwing!","error":"Symbol.dispose is throwing!"}],
  ["test/staging/explicit-resource-management/await-using-throws-from-symbol-dispose.js",{"sha256":"f8a83ef02c0a761490892c807dc32300fe2242808163951734de70f7747fdf70","kind":"fallback","probes":0,"profile":"asyncErmAbrupt","delay":"once","message":"Symbol.dispose is throwing!","error":"Symbol.dispose is throwing!"}],
  ["test/staging/explicit-resource-management/await-using-user-code-throws-after.js",{"sha256":"45af40fb6fc482153b83e16003007b590dc051182e98d2966a53bcd288e85dcd","kind":"after","probes":0,"profile":"asyncErmAbrupt","delay":"once","message":"User code is throwing!","error":"User code is throwing!"}],
  ["test/staging/explicit-resource-management/await-using-user-code-throws-before.js",{"sha256":"69aa79d8cf43f2861917f375fe04b31789d14807e38faeb0227a099681509ff1","kind":"before","probes":0,"profile":"asyncErmAbrupt","delay":"now","message":"User code is throwing!","error":"User code is throwing!"}],
  ["test/staging/explicit-resource-management/await-using-with-no-async-dispose-method.js",{"sha256":"b04baee4c84ef94f91dbfa46e8ef6d2e9f615717692854d5875754bdcc2562ca","kind":"absent","probes":0,"profile":"asyncErmAbrupt","delay":"now","message":"No dispose method"}],
]);
export function ermAbruptMetadata(row,profile,source) {
  if (profile !== "asyncErmAbrupt") return null;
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

// Only the second VM installs these taps. They record the four existing
// .then calls and attach markers solely to a separate resolved promise.
// No handler is added to the callback, helper or test promise.
const install = new Script(`
  (() => {
    const apply = Reflect.apply, then = Promise.prototype.then;
    const seed = Promise.resolve(), push = Array.prototype.push;
    const state = {testError:Test262Error,typeError:TypeError,suppressed:SuppressedError,
      ticks:0,calls:[],reactions:[],events:[],checks:[],instances:[],pushes:[]};
    function wrap(obj,k,trap) {
      obj[k] = new Proxy(obj[k],{apply:trap});
    }
    function note(k) { apply(push,state.events,[k]); }
    function mark() {
      state.ticks++;
      if (state.ticks < 3) apply(then,seed,[mark]);
    }
    let active = false;
    wrap(Array.prototype,"push",(fn,x,args) => {
      if (active) apply(push,state.pushes,[args]);
      return apply(fn,x,args);
    });
    wrap(globalThis,"asyncTest",(fn,x,args) => {
      state.testArity = args.length;
      wrap(args,0,(f,y,vs) => state.test = apply(f,y,vs));
      return apply(fn,x,args);
    });
    wrap(assert,"throwsAsync",(fn,x,args) => {
      note("expect");
      state.expected = args[0];
      state.message = args[2];
      state.helperArity = args.length;
      wrap(args,1,(f,y,vs) => {
        active = true;
        try { state.body = apply(f,y,vs); }
        finally { active = false; }
        apply(then,seed,[mark]);
        return state.body;
      });
      return state.helper = apply(fn,x,args);
    });
    wrap(Promise.prototype,"then",(fn,x,args) => {
      const i = state.calls.length;
      note("then"+i);
      const record = {input:x,arity:args.length};
      apply(push,state.calls,[record]);
      for (let j = 0; j < 2; ++j) wrap(args,j,(f,y,vs) => {
        apply(push,state.reactions,[{i,j,vs,ticks:state.ticks}]);
        note("run"+i+"."+j);
        return apply(f,y,vs);
      });
      return record.output = apply(fn,x,args);
    });
    wrap(assert,"sameValue",(fn,x,args) => {
      note("same");
      state.checks.push(args);
      return apply(fn,x,args);
    });
    wrap(globalThis,"assert",(fn,x,args) => {
      note("instance");
      state.instances.push(args);
      return apply(fn,x,args);
    });
    wrap(globalThis,"$DONE",(fn,x,args) => {
      note("done");
      return apply(fn,x,args);
    });
    return state;
  })()
`,{filename:"inspect-erm-abrupt.js"});

export function observeErmThrown(ctx,path,spec,post) {
  const {kind,delay} = spec;
  const s = install.runInContext(ctx,{timeout:1000});
  return result => {
    const report = path + " " + JSON.stringify([...s.events]) +
      " ticks=" + JSON.stringify(s.reactions.map(r => r.ticks));
    assert.equal(result,undefined,report);
    const bridge = delay === "now" ? ["run0.1","then3"] : ["then3","run0.1"];
    assert.deepEqual([...s.events],[
      "expect","then0","then1","then2",...bridge,"run1.1","run3.0",
      ...(post ? ["instance","same","same"] : []),"run2.0","done",
    ],report);
    assert.equal(s.testArity,1,report);
    assert.equal(s.helperArity,3,report);
    assert.equal(s.expected,post ? s.suppressed :
      kind === "absent" ? s.typeError : s.testError,report);
    assert.equal(s.message,spec.message,report);
    assert.equal(s.pushes.length,0,report);
    assert.equal(s.calls.length,4,report);
    const [body,settlement,done,adopt] = s.calls;
    assert.equal(body.input,s.body,report);
    assert.equal(done.input,s.test,report);
    assert.equal(adopt.input,settlement.output,report);
    const promises = [s.body,s.helper,s.test,settlement.input,...s.calls.map(c=>c.output)];
    assert.equal(new Set(promises).size,promises.length,report);
    for (const p of promises) assert.ok(types.isPromise(p),report);
    for (const c of s.calls) assert.equal(c.arity,2,report);
    assert.equal(s.reactions.length,4,report);
    const first = s.reactions[0];
    assert.equal(first.ticks,delay === "later" ? 2 : 1,report);
    assert.equal(s.ticks,3,report);
    const error = first.vs[0];
    assert.equal(Object.getPrototypeOf(error),s.expected.prototype,report);
    assert.equal(error.constructor,s.expected,report);
    for (const {j,vs} of s.reactions) {
      assert.equal(vs.length,1,report);
      assert.equal(vs[0],j ? error : undefined,report);
    }
    if (kind === "absent" || post) assert.ok(types.isNativeError(error),report);
    else {
      assert.equal(types.isNativeError(error),false,report);
      assert.equal(error.message,spec.error,report);
    }
    if (post) post(s,error,report);
  };
}

export function monitorErmAbrupt(ctx,path) {
  return observeErmThrown(ctx,path,cases.get(path));
}
