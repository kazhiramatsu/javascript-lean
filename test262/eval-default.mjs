import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { types } from "node:util";
import { Script } from "node:vm";

const plans = new Map([
  ["test/language/expressions/arrow-function/eval-var-scope-syntax-err.js",["evalDefaultSloppy","40e934786842de3b50e12eb0d0e9c82e07127836a3842497c081eed7d54e533e","arrow function body not evaluated"]],
  ["test/language/expressions/async-arrow-function/eval-var-scope-syntax-err.js",["asyncEvalDefaultSloppy","aac0e7ff33d8e98ae4d24a24876c92b477aa07e704246580080f3af5f143c3c8","function body is not evaluated"]],
  ["test/language/expressions/async-function/named-eval-var-scope-syntax-err.js",["asyncEvalDefaultSloppy","b29ee610b6c6742f7a3800d62e0bb80a760b69d2b7d5fab432390259f88949ef","function body is not evaluated"]],
  ["test/language/expressions/async-function/nameless-eval-var-scope-syntax-err.js",["asyncEvalDefaultSloppy","a3c941c4e4ea9d8cd05d6560ca2b95429a63f4b0f4834466da97d71d29b6e446","function body is not evaluated"]],
  ["test/language/expressions/async-generator/eval-var-scope-syntax-err.js",["evalDefaultSloppy","9d95bcadf68b12b14085ae8daa5e02b3272d07bd64dba9a266a12ac0e4f1d5e9","generator function body not evaluated"]],
  ["test/language/expressions/async-generator/named-eval-var-scope-syntax-err.js",["evalDefaultSloppy","f11b43abe42ba34c7d1ff1b528d006137f40d4196ec9220a2a21fb53609cc866","generator function body not evaluated"]],
  ["test/language/expressions/function/eval-var-scope-syntax-err.js",["evalDefaultSloppy","cf5fa31bc3a7bd1b42e8451aa97dace02aad66843df66cc747211a19b959cdd0","function body not evaluated"]],
  ["test/language/expressions/generators/eval-var-scope-syntax-err.js",["evalDefaultSloppy","55f96bc7485c947506b3aa75f8218dec5f1782cbaa8e6e641d3506319cd7c69c","generator function body not evaluated"]],
  ["test/language/expressions/object/method-definition/async-gen-meth-eval-var-scope-syntax-err.js",["evalDefaultSloppy","ae8f25df640d708a758f654d4bba543245a8a8c7829a5704bd2d28371a66ec99","generator method body not evaluated"]],
  ["test/language/expressions/object/method-definition/async-meth-eval-var-scope-syntax-err.js",["asyncEvalDefaultSloppy","5e85152fabc147ddd965ccd267cb4e7e8c142e78205cefa1918d9114ec3a62c5","function body is not evaluated"]],
  ["test/language/expressions/object/method-definition/gen-meth-eval-var-scope-syntax-err.js",["evalDefaultSloppy","fd7493592238c30ff4ae6a84740d92d2b38f9ff8f5c3392e76756a88b0580810","generator method body not evaluated"]],
  ["test/language/expressions/object/method-definition/meth-eval-var-scope-syntax-err.js",["evalDefaultSloppy","8d046a9be38d444405bcfb4daee7eb7d39eabab3b275a991c16646b2a46edd6a","method body not evaluated"]],
  ["test/language/statements/async-function/eval-var-scope-syntax-err.js",["asyncEvalDefaultSloppy","29865a812061e66fa971002d06c78ac4500fa0e2b2751533813f4e19de81900b","function body is not evaluated"]],
  ["test/language/statements/async-generator/eval-var-scope-syntax-err.js",["evalDefaultSloppy","313142a9d1d12bf4155928aaf6e5ef7771a7a39b0070caf4903f44d31d3b9599","generator function body not evaluated"]],
  ["test/language/statements/function/eval-var-scope-syntax-err.js",["evalDefaultSloppy","794cb526b9757815d020a52fa99e711b9e62aae573caaf40dcbf8d84f3ce3581","function body not evaluated"]],
  ["test/language/statements/generators/eval-var-scope-syntax-err.js",["evalDefaultSloppy","68635098aab3060cec3a28b0409542a0360393a2b0aba6aedd7478f3a3897a07","generator function body not evaluated"]],
]);

export const evalDefaultFor = path => plans.get(path)?.[0];
export const evalDefaultProfile = profile =>
  profile === "evalDefaultSloppy" || profile === "asyncEvalDefaultSloppy";

export function evalDefaultMetadata(row,profile) {
  const {path} = row;
  const fixed = plans.get(path);
  assert.ok(fixed,path);
  assert.equal(profile,fixed[0],path);
  assert.equal(row.sha256,fixed[1],path);
  const asynchronous = profile === "asyncEvalDefaultSloppy";
  const flags = asynchronous ? ["generated","async","noStrict"] : ["generated","noStrict"];
  assert.deepEqual([row.phase,row.type,row.flags,row.modes,row.includes],
    ["positive",null,flags,["sloppy"],[]],path);
  assert.deepEqual(row.harness,asynchronous
    ? ["assert.js","sta.js","doneprintHandle.js"] : ["assert.js","sta.js"],path);
  assert.ok(row.features.includes("default-parameters"),path);
  return {profile,asynchronous,checks:2};
}

// Call only after the pinned inventory and proof checks and before
// enabling string compilation. Never replace the intrinsic eval.
export function evalDefaultStrings(path,source,plan) {
  if (!plan) return false;
  const fixed = plans.get(path);
  assert.ok(fixed,path);
  assert.equal(plan.profile,fixed[0],path);
  assert.equal(plan.asynchronous,fixed[0] === "asyncEvalDefaultSloppy",path);
  assert.equal(createHash("sha256").update(source).digest("hex"),fixed[1],path);
  return true;
}

const inspectRealm = new Script(`[SyntaxError,eval,"callCount" in globalThis,"a" in globalThis]`,
  {filename:"eval-default-intrinsics.js"});

export function monitorEvalDefault(ctx,path,plan) {
  const {asynchronous} = plan;
  const [ctor,intrinsic,countExists,aExists] = inspectRealm.runInContext(ctx,{timeout:1000});
  assert.equal(countExists,false,path);
  assert.equal(aExists,false,path);
  const events = [];
  const caught = [];
  function hook(owner,key) {
    owner[key] = new Proxy(owner[key],{
      apply(fn,receiver,args) {
        const event = {key,args,count:ctx.callCount};
        events.push(event);
        if (key === "throws") {
          const test = new Proxy(args[1],{
            apply(callable,thisValue,values) {
              try { return Reflect.apply(callable,thisValue,values); }
              catch (e) { caught.push(e); throw e; }
            }
          });
          args = [args[0],test,...args.slice(2)];
        }
        const result = Reflect.apply(fn,receiver,args);
        event.ok = true;
        return result;
      }
    });
  }
  hook(ctx.assert,"throws");
  hook(ctx.assert,"sameValue");
  if (asynchronous) hook(ctx,"$DONE");
  return result => {
    if (asynchronous) assert.ok(types.isPromise(result),path);
    else assert.equal(result,undefined,path);
    const [again,after,hasCount,leaked] = inspectRealm.runInContext(ctx,{timeout:1000});
    assert.equal(again,ctor,path);
    assert.equal(after,intrinsic,path);
    assert.equal(hasCount,true,path);
    assert.equal(leaked,false,path);
    assert.equal(ctx.callCount,0,path);
    assert.deepEqual(events.map(e => e.key),
      asynchronous ? ["sameValue","sameValue","$DONE"] : ["throws","sameValue"],path);
    for (const event of events) {
      assert.equal(event.ok,true,path);
      assert.equal(event.count,0,path);
    }
    const [first,second,last] = events;
    assert.equal(first.args.length,2,path);
    assert.equal(first.args[0],ctor,path);
    if (asynchronous) {
      assert.equal(first.args[1],ctor,path);
      assert.equal(last.args.length,1,path);
      assert.equal(last.args[0],undefined,path);
    } else {
      assert.equal(caught.length,1,path);
      assert.ok(caught[0] instanceof ctor,path);
      assert.equal(caught[0].constructor,ctor,path);
    }
    assert.equal(second.args.length,3,path);
    assert.equal(second.args[0],0,path);
    assert.equal(second.args[1],0,path);
    assert.equal(second.args[2],plans.get(path)[2],path);
  };
}
