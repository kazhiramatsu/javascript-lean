import assert from "node:assert/strict";
import { Script } from "node:vm";
import { pinned, scripts } from "./function-checked.mjs";
import { makeObserver, sameChecks } from "./try-flow.mjs";
import { requireSmShell } from "./sm-shell.mjs";
import { traceSyntaxErrors } from "./sm-eval-syntax.mjs";

const cases = new Map([
  ["test/staging/sm/generators/syntax.js",{"sha256":"4a7ab5cf02d7e9a0d134f17de8a473b182771e4205acc5cfeb964d20d92eddb1","kind":"yield","probes":15,"profile":"smGeneratorSyntax","dynamic":true,"errors":13,"indirect":11}],
]);

const helpers=new Map(scripts).set("sm/non262-generators-shell.js",
  "a489ee0e718066080dae7766f4884e1f69ede4e6391b1372f022818e6c90bad6");
const permitted=pinned(cases,new Map([["smGeneratorSyntax",{
  flags:["noStrict"],modes:["sloppy"],includes:["sm/non262-generators-shell.js"]
}]]),helpers);
export const permitsEval=(row,profile)=>row.features?.length===0 && permitted.permitsEval(row,profile);
export function verifyEval(row,profile,harness) {
  if(profile!=="smGeneratorSyntax") return false;
  assert.deepEqual(row.features,[],row.path);
  requireSmShell(harness);
  return permitted.verifyEval(row,profile,harness);
}

const expected=[
  "function* g() { yield\n* foo }",
  "function* g() { yield ? yield : yield }",
  "function* yield() { 'use strict'; (yield 3) + (yield 4); }",
  "function f() { 'use strict'; yield: 1 }",
  "function* g() { yield: 1 }",
  "function* g() { yield = 10; }",
  "function* g() { yield 3 + yield 4; }",
  "function f() { 'use strict'; var yield = 13; }",
  "function f() { (function* yield() {}); }",
  "function* g() { (function* yield() {}); }",
  "function* g() { function yield() {} }",
  "function* g() { function* yield() {} }",
  "function* g(yield) { yield (10); }"
];

export const smGeneratorSyntax=makeObserver(cases,(ctx,row,mode,spec,source)=>{
  const {path}=row;
  permitted.requireSource(row,spec,source);
  assert.equal(mode,"sloppy",path);
  assert.equal(expected.length,spec.errors,path);
  const checked=traceSyntaxErrors(ctx,path,expected.map(()=>null));
  const yielded=sameChecks(ctx,path,[[undefined,undefined],[false,false]]);
  let calls=0,indirect=0,results=0;
  const proto=new Script("Object.getPrototypeOf((function*(){}).prototype)").runInContext(ctx,{timeout:1000});
  const errors=new Set();
  function record(method) {
    const intrinsic=ctx[method];
    ctx[method]=new Proxy(intrinsic,{
      apply(fn,self,args) {
        assert.equal(args.length,1,path);
        assert.equal(method,calls<2?"Function":"eval",path);
        assert.equal(args[0],expected[calls],path);
        if(method==="eval") indirect++;
        calls++;
        try { Reflect.apply(fn,self,args); }
        catch(error) {
          assert.equal(Object.getPrototypeOf(error),ctx.SyntaxError.prototype,path);
          assert.ok(!errors.has(error),path);
          errors.add(error);
          throw error;
        }
        assert.fail(path);
      }
    });
  }
  // All eval references in the accepted helper go through the evil alias.
  // Reflect.apply on the original preserves that indirect goal.
  record("Function");
  record("eval");
  proto.next=new Proxy(proto.next,{
    apply(fn,self,args) {
      assert.equal(calls,1,path);
      assert.equal(results++,0,path);
      assert.equal(args.length,0,path);
      const result=Reflect.apply(fn,self,args);
      assert.equal(Object.getPrototypeOf(result),ctx.Object.prototype,path);
      assert.deepEqual(Reflect.ownKeys(result),["value","done"],path);
      assert.equal(result.value,undefined,path);
      assert.equal(result.done,false,path);
      return result;
    }
  });
  return result=>{
    checked();
    yielded();
    assert.equal(result,undefined,path);
    assert.equal(results,1,path);
    assert.equal(calls,spec.errors,path);
    assert.equal(errors.size,calls,path);
    assert.equal(indirect,spec.indirect,path);
    assert.equal(calls+2*results,spec.probes,path);
    assert.equal(ctx.f.name,"f",path);
    assert.equal(ctx.g.name,"g",path);
    assert.equal(ctx.yield.name,"yield",path);
  };
});
