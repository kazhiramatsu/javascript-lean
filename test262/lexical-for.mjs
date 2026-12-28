import { Script } from "node:vm";
import assert from "node:assert/strict";
import { bindings, instrument, makeObserver, sameChecks } from "./try-flow.mjs";

const cases = new Map([
  ["test/language/statements/let/syntax/let-closure-inside-condition.js",{"sha256":"35275296039bcdfdb741d2a530a6f3e069b9044eefc6c25d863ca6b0bf9c910e","kind":"condition","probes":5}],
  ["test/language/statements/let/syntax/let-closure-inside-initialization.js",{"sha256":"3019ff6fbc9a5cd857d679445854a473868cd3d749c52b711996a9ca69da5982","kind":"initializer","probes":5}],
  ["test/language/statements/let/syntax/let-closure-inside-next-expression.js",{"sha256":"43d04fa2d1b0721e2373a789b9779a9c4e6b01024a4247932a77a3c446e07b7d","kind":"update","probes":5}],
  ["test/language/statements/let/syntax/let-iteration-variable-is-freshly-allocated-for-each-iteration-multi-let-binding.js",{"sha256":"bf82e8ff1a5b418146d7d251c2647165f645d023e38be725fd5864cb357b16cb","kind":"paired","probes":10}],
  ["test/language/statements/let/syntax/let-iteration-variable-is-freshly-allocated-for-each-iteration-single-let-binding.js",{"sha256":"8c3b3cf4ac43092687cf8862386f33311c431cf62326b307bd868992ff287838","kind":"body","probes":5}],
]);

function expected(kind,index,right) {
  if (kind === "initializer") return 0;
  return index + (right ? 10 : kind === "update" ? 1 : 0);
}

function evaluate(ctx,expression) {
  return new Script(expression).runInContext(ctx,{timeout:1000});
}

function inspect(ctx,path,kind,pushes) {
  const arrays = [evaluate(ctx,"a")];
  if (kind === "paired") arrays.push(evaluate(ctx,"b"));
  const n = kind === "condition" ? 6 : 5;
  const functions = new Set();
  const arraysPrototype = evaluate(ctx,"Array.prototype");
  const functionsPrototype = evaluate(ctx,"Function.prototype");
  for (const a of arrays) {
    assert.ok(Array.isArray(a),path);
    assert.equal(Object.getPrototypeOf(a),arraysPrototype,path);
    assert.equal(a.length,n,path);
    assert.equal(Reflect.ownKeys(a).length,n+1,path);
  }
  let call = 0;
  for (let k=0;k<n;k++) {
    for (let lane=0;lane<arrays.length;lane++) {
      const a = arrays[lane];
      const d = Object.getOwnPropertyDescriptor(a,k);
      assert.ok(d && d.writable && d.configurable && d.enumerable,path);
      const f = d.value;
      assert.equal(typeof f,"function",path);
      assert.equal(Object.getPrototypeOf(f),functionsPrototype,path);
      assert.equal(f.length,0,path);
      assert.equal(f.name,kind === "initializer" ? "f" : "",path);
      const held = pushes[call++];
      assert.ok(held,path);
      assert.equal(held.receiver,a,path);
      assert.equal(held.arg,f,path);
      assert.equal(held.result,k+1,path);
      functions.add(f);
      assert.equal(Reflect.apply(f,a,[]),expected(kind,k,lane===1),path);
    }
  }
  assert.equal(pushes.length,call,path);
  assert.equal(functions.size,kind === "initializer" ? 1 : n*arrays.length,path);
  for (const x of ["i","j","k","f"]) assert.equal(evaluate(ctx,"typeof "+x),"undefined",path);
}

export const observer = makeObserver(cases,(ctx,row,mode,spec,source) => {
  const {path} = row;
  const {kind} = spec;
  const checks = [];
  for (let i=0;i<5;i++) {
    const a = expected(kind,i,false);
    checks.push([a,a]);
    if (kind === "paired") checks.push([i+10,i+10]);
  }
  assert.equal(checks.length,spec.probes,path);
  const complete = sameChecks(ctx,path,checks);
  return result => {
    assert.equal(result,undefined,path);
    complete();
    bindings(ctx,path,["a","b","i","j","k","f"],new Map());
    instrument(row,mode,spec,source,other => {
      const records = [];
      const proto = evaluate(other,"Array.prototype");
      proto.push = new Proxy(proto.push,{
        apply(target,receiver,args) {
          assert.equal(args.length,1,path);
          const value = Reflect.apply(target,receiver,args);
          records.push({receiver,arg:args[0],result:value});
          return value;
        }
      });
      return final => {
        assert.equal(final,undefined,path);
        inspect(other,path,kind,records);
      };
    });
  };
});
