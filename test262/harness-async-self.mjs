import assert from "node:assert/strict";
import { Script } from "node:vm";
import { sha256 } from "./inventory.mjs";
import { makeObserver } from "./try-flow.mjs";
import { requireAssertionHelpers } from "./harness-self.mjs";

const cases = new Map([
  ["test/harness/asyncHelpers-asyncTest-func-throws-sync.js",{"sha256":"716e9618713cd6b553b522cfea8cd857795778b1b25829328a342b332e852981","kind":"thrown","probes":3,"profile":"harnessAsyncSelf"}],
  ["test/harness/asyncHelpers-asyncTest-without-async-flag.js",{"sha256":"e079bfd798efd7d26ef013d2803b47248bcb5b3145774e2be9126b984902a706","kind":"absent","probes":2,"profile":"harnessAsyncSelf"}],
  ["test/harness/asyncHelpers-asyncTest-rejects-non-callable.js",{"sha256":"c04dde1701852fdf32fe4e8a3db6515048b8f204ceadf8736ce2b451f2d97eac","kind":"entry","probes":1,"profile":"harnessAsyncSelfArray"}],
  ["test/harness/asyncHelpers-asyncTest-return-not-thenable.js",{"sha256":"d0a40d0944b83106e47c612815524f11159cf7d8759617a55d7170b392c498a5","kind":"result","probes":1,"profile":"harnessAsyncSelfArray"}],
]);


export function requireAsyncSelfHelpers(harness,array=false) {
  requireAssertionHelpers(harness);
  assert.equal(sha256(harness.get("asyncHelpers.js")),
    "9132aa08e6814bc5b2a573b0ea49f1e20621be1c3ed95e447a2a2407c983ddd5");
  if (array) assert.equal(sha256(harness.get("compareArray.js")),
    "3330423fe116cd96db70077d194471319ae9767ba1c8e2f73d7c133c5204509d");
}

function prepare(ctx,{path},_mode,{kind}) {
  assert.equal("$DONE" in ctx,false,path);
  assert.equal(typeof ctx.asyncTest,"function",path);
  assert.equal(typeof ctx.assert.throwsAsync,"function",path);
  return result => {
    assert.equal(result,undefined,path);
    if (kind==="absent") {
      assert.equal("$DONE" in ctx,false,path);
      assert.equal(typeof ctx.makePromise,"function",path);
    } else {
      assert.equal(typeof ctx.$DONE,"function",path);
      if (kind==="thrown") {
        assert.equal(ctx.called,true,path);
        assert.equal(ctx.msg,"Should not be rethrown",path);
      } else {
        const values = new Script("doneValues").runInContext(ctx,{timeout:1000});
        assert.deepEqual([...values],Array(6).fill(true),path);
      }
    }
  };
}

const pick = profile => new Map([...cases].filter(([,s])=>s.profile===profile));
export const harnessAsyncSelf = makeObserver(pick("harnessAsyncSelf"),prepare);
export const harnessAsyncSelfArray = makeObserver(pick("harnessAsyncSelfArray"),prepare);

// Only the second realm is instrumented. Nothing installs a host $DONE.
export function traceHarnessAsyncSelf(ctx,script,path) {
  const spec = cases.get(path);
  assert.ok(spec,path);
  const {kind,probes} = spec;
  const finish = prepare(ctx,{path},null,spec);
  const saved = [], calls = [], reports = [], inputs = [], invoked = [], checks = [];
  let observed, active = -1;
  function hook(o,k,apply) {
    const d = Object.getOwnPropertyDescriptor(o,k);
    saved.push([o,k,d]);
    Object.defineProperty(o,k,{...d,value:new Proxy(d.value,{apply})});
  }
  function error(e,ctor,msg) {
    assert.equal(Object.getPrototypeOf(e),ctor.prototype,path);
    assert.equal(e.constructor,ctor,path);
    if (msg!==undefined) assert.equal(e.message,msg,path);
  }
  function listen() {
    if (kind==="absent") {
      assert.equal("$DONE" in ctx,false,path);
      return;
    }
    if (observed) { assert.equal(ctx.$DONE,observed,path); return; }
    hook(ctx,"$DONE",(fn,x,args) => {
      assert.equal(args.length,1,path);
      assert.equal(active,reports.length,path);
      const e = args[0];
      if (kind==="result") error(e,ctx.TypeError);
      else if (kind==="entry") error(e,ctx.Test262Error,"asyncTest called with non-function argument");
      else {
        error(e,ctx.Test262Error,ctx.msg);
        assert.equal(e,invoked[0],path);
        assert.equal(ctx.called,false,path);
      }
      reports.push(e);
      const result = Reflect.apply(fn,x,args);
      assert.equal(result,undefined,path);
      if (kind==="thrown") assert.equal(ctx.called,true,path);
      return result;
    });
    observed = ctx.$DONE;
  }
  for (const k of ["throws","sameValue","compareArray","assert"]) {
    hook(k==="assert"?ctx:ctx.assert,k,(f,x,args) => {
      if (k==="assert") assert.equal(args[0],true,path);
      if (k==="throws") assert.equal(args[0],ctx.Test262Error,path);
      if (k==="sameValue") {
        assert.equal(args[0],ctx.msg,path);
        assert.equal(args[1],ctx.msg,path);
      }
      if (k==="compareArray") {
        assert.notEqual(args[0],args[1],path);
        for (const x of args) assert.deepEqual([...x],Array(6).fill(true),path);
      }
      checks.push(k);
      return Reflect.apply(f,x,args);
    });
  }
  hook(ctx,"asyncTest",(f,x,args) => {
    listen();
    const index = calls.length;
    calls.push(args.length);
    active = index;
    try {
      if (kind==="entry") inputs.push(args[0]);
      else {
        assert.equal(args.length,1,path);
        if (kind==="absent") assert.equal(args[0],ctx.makePromise,path);
        args[0] = new Proxy(args[0],{apply(g,o,a){
          assert.equal(a.length,0,path);
          try {
            const result = Reflect.apply(g,o,a);
            invoked.push(result);
            return result;
          } catch(e) { invoked.push(e); throw e; }
        }});
      }
      let result;
      try { result = Reflect.apply(f,x,args); }
      catch(e) {
        if (kind!=="absent") throw e;
        error(e,ctx.Test262Error,"asyncTest called without async flag");
        throw e;
      }
      assert.notEqual(kind,"absent",path);
      assert.equal(reports.length,index+1,path);
      assert.equal(result,undefined,path);
      return result;
    } finally { active = -1; }
  });
  try {
    finish(script.runInContext(ctx,{timeout:1000}));
    const list = kind==="entry" || kind==="result";
    assert.deepEqual(calls,list ? [1,1,1,1,1,kind==="entry"?0:1] : [1],path);
    assert.equal(reports.length,list?6:kind==="thrown"?1:0,path);
    assert.equal(new Set(reports).size,reports.length,path);
    assert.equal(checks.length,probes,path);
    assert.deepEqual(checks,list ? ["compareArray"] :
      kind==="thrown"?["assert","sameValue","assert"]:["assert","throws"],path);
    if (list) {
      const actual = kind==="entry"?inputs:invoked;
      assert.equal(actual.length,6,path);
      assert.equal(actual[0],null,path);
      assert.equal(Object.getPrototypeOf(actual[1]),ctx.Object.prototype,path);
      assert.deepEqual(Reflect.ownKeys(actual[1]),[],path);
      assert.deepEqual(actual.slice(2,5),["string",42,undefined],path);
      if (kind==="result") assert.equal(typeof actual[5],"function",path);
      else assert.equal(actual[5],undefined,path);
    }
    assert.equal(invoked.length,kind==="absent"||kind==="entry"?0:kind==="thrown"?1:6,path);
  } finally {
    for (const [o,k,d] of saved.reverse()) Object.defineProperty(o,k,d);
  }
}
