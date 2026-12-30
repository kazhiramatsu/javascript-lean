import assert from "node:assert/strict";
import { makeObserver, noFailure } from "./try-flow.mjs";

const cases = new Map([
  ["test/staging/explicit-resource-management/async-disposable-stack-adopt-and-defer-not-callable.js",{"sha256":"422c0bbad2328506499a73f63d4c21187dc56684cdafd3bcb8455039e93c7ff7","kind":"callbacks","probes":2,"profile":"ermLocal"}],
  ["test/staging/explicit-resource-management/async-disposable-stack-move.js",{"sha256":"08bf0ec5f37229552fee6fe5f17ee74caf3394609cee498df48bfa2a37cd4da2","kind":"move","probes":1,"profile":"ermLocal"}],
  ["test/staging/explicit-resource-management/async-disposable-stack-use.js",{"sha256":"4d8f6948184575c4ad49b00e8d4370986f0b3a931694b0c2b31b590b3be5f2f6","kind":"values","probes":4,"profile":"ermLocal"}],
  ["test/staging/explicit-resource-management/disposable-stack-dispose-return-undefined.js",{"sha256":"e2e6c9e080b9e5f3b148d4262431e8663f83839cdf1e9593e41d16fbeb3e510c","kind":"empty","probes":1,"profile":"ermLocal"}],
  ["test/staging/explicit-resource-management/disposable-stack-disposed-getter.js",{"sha256":"ab8782c828a971d7480740d26d8608c10d89755c649567a1c47c7865416df257","kind":"getters","probes":2,"profile":"ermLocal"}],
  ["test/staging/explicit-resource-management/disposable-stack-re-entry.js",{"sha256":"2f63010011604b26444e0a2d4cac254769e71fc8af3ec847d728d93029078143","kind":"again","probes":1,"profile":"ermLocalCompare"}],
]);

const expected = {
  callbacks:["adopt:error","throws","defer:error","throws"],
  values:["use:error","throws","use:error","throws","use:error","throws","use:error","throws"],
  move:["use","use","move","different"],
  empty:["dispose:open","dispose:done","same"],
  getters:["use","dispose:open","callback","dispose:done","get:true","same",
           "use","get:false","same"],
  again:["use","dispose:open","callback","dispose:closed","dispose:done","dispose:done","array"],
};

function monitor(ctx,{path},_mode,{kind,probes}) {
  const isAsync = ["callbacks","values","move"].includes(kind);
  const proto = (isAsync ? ctx.AsyncDisposableStack : ctx.DisposableStack).prototype;
  const symbol = isAsync ? ctx.Symbol.asyncDispose : ctx.Symbol.dispose;
  const flag = Object.getOwnPropertyDescriptor(proto,"disposed");
  const disposed = x => Reflect.apply(flag.get,x,[]);
  const trace = [];
  const stacks = new Set();
  const resources = [];
  const errors = new Set();
  const saved = [];
  const noErrors = noFailure(ctx,path);
  let checks = 0, oldStack, movedStack;
  function trap(on,key,handler) {
    const d = Object.getOwnPropertyDescriptor(on,key);
    assert.equal(typeof d.value,"function",path);
    saved.push([on,key,d]);
    Object.defineProperty(on,key,{...d,value:new Proxy(d.value,{apply:handler})});
  }
  function callback(obj) {
    assert.ok(!resources.includes(obj),path);
    resources.push(obj);
    trap(obj,symbol,(fn,self,args) => {
      assert.equal(self,obj,path);
      assert.equal(args.length,0,path);
      assert.equal(disposed(oldStack),true,path);
      trace.push("callback");
      const out = Reflect.apply(fn,self,args);
      assert.equal(out,kind==="again" ? undefined : 42,path);
      return out;
    });
  }
  const methods = isAsync ? ["adopt","defer","use","move"] : ["use","dispose"];
  for (const method of methods) trap(proto,method,(fn,self,args) => {
    assert.equal(Object.getPrototypeOf(self),proto,path);
    const closed = disposed(self);
    assert.equal(closed,method==="dispose" && kind==="again" && trace.includes("callback"),path);
    stacks.add(self);
    if (kind==="values" || kind==="callbacks") {
      assert.equal(stacks.size,checks+1,path);
      assert.equal(args.length,method==="adopt" ? 2 : 1,path);
      if (kind==="callbacks" || checks===0) {
        assert.equal(args[0],42,path);
        if (method==="adopt") assert.equal(args[1],43,path);
      } else {
        const d = Object.getOwnPropertyDescriptor(args[0],symbol);
        assert.ok(d && Object.hasOwn(d,"value"),path);
        assert.equal(d.value,[42,null,undefined,42][checks],path);
        assert.equal(args[0].value,1,path);
      }
      try { Reflect.apply(fn,self,args); }
      catch (error) {
        assert.equal(Object.getPrototypeOf(error),ctx.TypeError.prototype,path);
        assert.ok(!errors.has(error),path);
        errors.add(error);
        assert.equal(disposed(self),false,path);
        trace.push(method+":error");
        throw error;
      }
      assert.fail(path);
    }
    if (method==="use") {
      assert.equal(args.length,1,path);
      if (kind==="move" && oldStack) assert.equal(self,oldStack,path);
      oldStack = self;
      if (kind!=="again") assert.equal(args[0].value,kind==="move" ? resources.length+1 : 1,path);
      callback(args[0]);
      const result = Reflect.apply(fn,self,args);
      assert.equal(result,args[0],path);
      assert.equal(disposed(self),false,path);
      trace.push("use");
      return result;
    }
    assert.equal(args.length,0,path);
    if (method==="move") {
      assert.equal(self,oldStack,path);
      movedStack = Reflect.apply(fn,self,args);
      assert.notEqual(movedStack,self,path);
      assert.equal(Object.getPrototypeOf(movedStack),proto,path);
      assert.equal(disposed(self),true,path);
      assert.equal(disposed(movedStack),false,path);
      trace.push("move");
      return movedStack;
    }
    assert.equal(method,"dispose",path);
    if (kind!=="empty") assert.equal(self,oldStack,path);
    trace.push(closed ? "dispose:closed" : "dispose:open");
    const result = Reflect.apply(fn,self,args);
    assert.equal(result,undefined,path);
    assert.equal(disposed(self),true,path);
    trace.push("dispose:done");
    return result;
  });
  if (kind==="getters") {
    saved.push([proto,"disposed",flag]);
    Object.defineProperty(proto,"disposed",{...flag,get:new Proxy(flag.get,{
      apply(fn,self,args) {
        assert.equal(self,oldStack,path);
        const result = Reflect.apply(fn,self,args);
        trace.push("get:"+result);
        return result;
      }
    })});
  }
  const assertion = kind==="move" ? "notSameValue" : kind==="again" ? "compareArray" :
    kind==="empty" || kind==="getters" ? "sameValue" : "throws";
  trap(ctx.assert,assertion,(fn,self,args) => {
    assert.equal(args.length,["throws"].includes(assertion) || kind==="getters" ? 3 : 2,path);
    if (assertion==="throws") {
      assert.equal(args[0],ctx.TypeError,path);
      assert.equal(typeof args[1],"function",path);
    } else if (kind==="move") {
      assert.equal(args[0],oldStack,path);
      assert.equal(args[1],movedStack,path);
    } else if (kind==="again") {
      assert.notEqual(args[0],args[1],path);
      for (const a of args) {
        assert.ok(Array.isArray(a),path);
        assert.equal(a.length,1,path);
        assert.equal(a[0],42,path);
      }
    } else {
      const actual = kind==="getters" ? checks===0 : undefined;
      assert.equal(args[0],actual,path);
      assert.equal(args[1],actual,path);
    }
    const output = Reflect.apply(fn,self,args);
    assert.equal(output,undefined,path);
    checks++;
    if (assertion==="throws") assert.equal(errors.size,checks,path);
    trace.push(assertion==="throws" ? "throws" : kind==="move" ? "different" : kind==="again" ? "array" : "same");
    return output;
  });
  return result => {
    try {
      noErrors();
      assert.equal(result,undefined,path);
      assert.equal(checks,probes,path);
      assert.equal(stacks.size,probes,path);
      assert.deepEqual(trace,expected[kind],path);
    } finally {
      for (const [on,k,d] of saved.reverse()) Object.defineProperty(on,k,d);
    }
  };
}

const select = profile => makeObserver(new Map([...cases].filter(([,p]) => p.profile===profile)),monitor);
export const ermLocal = select("ermLocal");
export const ermLocalCompare = select("ermLocalCompare");
