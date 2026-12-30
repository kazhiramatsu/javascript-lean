import assert from "node:assert/strict";
import { sha256 } from "./inventory.mjs";
import { makeObserver } from "./try-flow.mjs";
import { requireAssertionHelpers } from "./harness-self.mjs";

const cases = new Map([
  ["test/harness/deepEqual-array.js",{"sha256":"805bab96b8ce9cb6cc286d9c0099cce3d394038a91f4d49a5248272f55487534","kind":"array","probes":4,"profile":"harnessDeep","first":2}],
  ["test/harness/deepEqual-circular.js",{"sha256":"ae574eead9ca1f552df14c8f8781bebf112d22adc81dcb14746d9d3f98b4fca8","kind":"cycle","probes":1,"profile":"harnessDeep","first":1}],
  ["test/harness/deepEqual-deep.js",{"sha256":"6c81599d07378f3dec9ecaa5c27aa1136756ed7e3360926aded1025333d38fea","kind":"deep","probes":3,"profile":"harnessDeep","first":1}],
  ["test/harness/deepEqual-mapset.js",{"sha256":"b8d23b303909ff630d06df9a15739e9a1462d2fc126a8acfdc60bd487150e476","kind":"keyed","probes":9,"profile":"harnessDeep","first":4}],
  ["test/harness/deepEqual-object.js",{"sha256":"88ab4cba380e9c51566bcf02ce153de1752209afbd5309138ba6eae0927d00e2","kind":"object","probes":4,"profile":"harnessDeep","first":2}],
  ["test/harness/deepEqual-primitives-bigint.js",{"sha256":"a4b8440bb5b7b3cffac654d12b648684e3bbf48e86929602b8e8b435bcaff43f","kind":"bigint","probes":4,"profile":"harnessDeep","first":2}],
  ["test/harness/deepEqual-primitives.js",{"sha256":"a866b96597fd80c59cdf1e5e04b9312f3c1c82fb46b2890f5583bb2b71b5281e","kind":"primitive","probes":19,"profile":"harnessDeep","first":10}],
]);


export function requireDeepHelpers(harness) {
  requireAssertionHelpers(harness);
  assert.equal(sha256(harness.get("deepEqual.js")),
    "b884b27b927d91c62eb9fc7d2ff9d76050d524d8179b9993eda3d5a2d9f86525");
}

export const deepFeatures = path => cases.get(path).kind === "bigint" ? ["BigInt"] : [];

function prepare(ctx,{path},_mode,{kind}) {
  assert.equal(typeof ctx.assert.deepEqual,"function",path);
  return result => {
    assert.equal(result,undefined,path);
    if (kind === "cycle") {
      const {a,b} = ctx;
      assert.notEqual(a,b,path);
      for (const [self,other] of [[a,b],[b,a]]) {
        assert.equal(Object.getPrototypeOf(self),ctx.Object.prototype,path);
        assert.deepEqual(Object.keys(self),["x","a","b"],path);
        assert.equal(self.x,1,path);
        assert.equal(self.a,self,path);
        assert.equal(self.b,other,path);
      }
    } else if (kind === "primitive") {
      assert.equal(typeof ctx.s1,"symbol",path);
      assert.equal(typeof ctx.s2,"symbol",path);
      assert.equal(String(ctx.s1),String(ctx.s2),path);
      assert.notEqual(ctx.s1,ctx.s2,path);
    }
  };
}

export const harnessDeep = makeObserver(cases,prepare);

const failures = {
  cycle:[],
  array:[["[]","[1]"],['[1, "a", true]','[1, "a", false]']],
  deep:[["Object {}","Object {a: Object {x: 1}, b: [true]}"],
    ["Object {a: Object {x: 1}, b: [true]}","Object {a: Object {x: 1}, b: [false]}"]],
  keyed:[
    ["Set {}","Set {1}"],['Set {1, "a", true}','Set {1, "a", false}'],
    ["Map {}",'Map {1 => "a", "b" => true}'],
    ['Map {1 => "a", "b" => true}','Map {1 => "a", "b" => false}'],
    ['Map {1 => "a", "b" => true}','Set {[1, "a"], ["b", false]}']
  ],
  object:[["Object {}","Object {a: 1, b: true}"],
    ["Object {a: 1, b: true}","Object {a: 1, b: false}"]],
  bigint:[["1n","1"],["1n","2n"]],
  primitive:[
    ["null","0"],["undefined","0"],['""',"0"],['"1"',"1"],['"1"','"2"'],
    ["true","1"],["true","false"],["Symbol()",'"Symbol()"'],["Symbol()","Symbol()"]
  ]
};

// Only the second realm is instrumented. Do not use deepEqual to inspect
// its own values. Preserve the original objects, error and call receivers.
export function traceHarnessDeep(ctx,script,path) {
  const plan = cases.get(path);
  assert.ok(plan,path);
  const {kind,probes,first} = plan;
  const finish = prepare(ctx,{path},null,plan);
  const changes = [], calls = [], caught = [];
  let active;
  function hook(obj,key,apply) {
    const d = Object.getOwnPropertyDescriptor(obj,key);
    changes.push([obj,key,d]);
    Object.defineProperty(obj,key,{...d,value:new Proxy(d.value,{apply})});
  }
  const deep = ctx.assert.deepEqual;
  try {
    hook(deep,"_compare",(fn,self,args)=>{
      const answer = Reflect.apply(fn,self,args);
      active.comparisons.push({args,answer});
      return answer;
    });
    hook(deep,"format",(fn,self,args)=>{
      if (args.length===1) active.roots.push(args[0]);
      return Reflect.apply(fn,self,args);
    });
    hook(ctx.assert,"deepEqual",(fn,self,args)=>{
      const call = {args,comparisons:[],roots:[],assertions:[]};
      active = call;
      calls.push(call);
      try { return call.result = Reflect.apply(fn,self,args); }
      catch (e) { call.error=e; throw e; }
      finally { active=undefined; }
    });
    hook(ctx.assert,"throws",(fn,self,args)=>{
      const i=calls.length;
      const answer=Reflect.apply(fn,self,args);
      caught.push({args,i,answer,end:calls.length});
      return answer;
    });
    hook(ctx,"assert",(fn,self,args)=>{
      active.assertions.push(args);
      return Reflect.apply(fn,self,args);
    });
    finish(script.runInContext(ctx,{timeout:1000}));
  } finally {
    for (const [obj,k,d] of changes.reverse()) Object.defineProperty(obj,k,d);
  }
  assert.equal(calls.length,probes,path);
  assert.equal(caught.length,probes-first,path);
  assert.equal(caught.length,failures[kind].length,path);
  const errors = new Set();
  for (const [i,call] of calls.entries()) {
    const ok = i<first;
    assert.equal(call.args.length,2,path);
    assert.equal(call.comparisons.length,1,path);
    const [{args,answer}] = call.comparisons;
    assert.equal(args.length,2,path);
    assert.equal(args[0],call.args[0],path);
    assert.equal(args[1],call.args[1],path);
    assert.equal(answer,ok,path);
    assert.equal(call.assertions.length,1,path);
    const [test] = call.assertions;
    assert.equal(test.length,2,path);
    assert.equal(test[0],ok,path);
    if (ok) {
      assert.equal(call.roots.length,0,path);
      assert.equal(test[1],undefined,path);
      assert.equal(call.result,undefined,path);
      assert.ok(!("error" in call),path);
    } else {
      assert.equal(call.roots.length,2,path);
      assert.equal(call.roots[0],args[0],path);
      assert.equal(call.roots[1],args[1],path);
      const [l,r] = failures[kind][i-first];
      const message = "Expected " + l + " to be structurally equal to " + r + ". ";
      assert.equal(test[1],message,path);
      assert.equal(Object.getPrototypeOf(call.error),ctx.Test262Error.prototype,path);
      assert.equal(call.error.constructor,ctx.Test262Error,path);
      assert.equal(call.error.message,message,path);
      errors.add(call.error);
      const check = caught[i-first];
      assert.equal(check.i,i,path);
      assert.equal(check.end,i+1,path);
      assert.equal(check.args.length,2,path);
      assert.equal(check.args[0],ctx.Test262Error,path);
      assert.equal(typeof check.args[1],"function",path);
      assert.equal(check.answer,undefined,path);
    }
  }
  assert.equal(errors.size,caught.length,path);
  if (kind==="cycle") {
    assert.equal(calls[0].args[0],ctx.a,path);
    assert.equal(calls[0].args[1],ctx.b,path);
  } else if (kind==="primitive") {
    assert.equal(calls[5].args[0],ctx.s1,path);
    assert.equal(calls[5].args[1],ctx.s1,path);
    assert.equal(calls[9].args[0].valueOf(),ctx.s1,path);
    assert.equal(calls.at(-1).args[0],ctx.s1,path);
    assert.equal(calls.at(-1).args[1],ctx.s2,path);
  }
}
