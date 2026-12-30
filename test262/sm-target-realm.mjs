import assert from "node:assert/strict";
import { Script } from "node:vm";
import { scriptContext } from "./realm.mjs";
import { pinned } from "./function-checked.mjs";
import { makeObserver } from "./try-flow.mjs";

const cases = new Map([
  ["test/staging/sm/class/newTargetCCW.js",{"sha256":"339b48b0dbd61b7ee31d39b65c42056fbe2b8523177921ea6d5dc68d8b1543e4","kind":"foreign","probes":1100,"profile":"smTargetRealm","dynamic":true}],
]);

const gate = pinned(cases,new Map([
  ["smTargetRealm",{flags:[],modes:["sloppy","strict"]}]
]));

// Use this only as a precondition. The main Script's strings permission
// remains false. The foreign context below gets its own permission.
export function verifyEval(row,profile,harness) {
  if (profile !== "smTargetRealm") return false;
  assert.deepEqual(row.features,[],row.path);
  assert.equal(gate.verifyEval(row,profile,harness),true,row.path);
  return true;
}

export const smTargetRealm = makeObserver(cases,(ctx,row,mode,spec,source) => {
  const {path} = row;
  gate.requireSource(row,spec,source);
  assert.ok(gate.permitsEval(row,spec.profile),path);
  const local = ctx.eval;
  let foreign, intrinsic, count = 0, comparisons = 0;
  for (const name of ["$262","g","f","accept"]) assert.equal(name in ctx,false,path);
  const host = Object.freeze({
    __proto__:null,
    createRealm(...args) {
      assert.equal(this,host,path);
      assert.equal(++count,1,path);
      assert.equal(args.length,0,path);
      assert.equal(comparisons,0,path);
      const fresh = scriptContext({codeGeneration:{strings:true,wasm:false}});
      foreign = new Script("globalThis").runInContext(fresh,{timeout:1000});
      intrinsic = foreign.eval;
      for (const key of ["eval","Object","Function","Array","TypeError"]) {
        assert.equal(typeof foreign[key],"function",path);
        assert.notEqual(foreign[key],ctx[key],path);
      }
      for (const name of ["$262","assert","f","g","accept"]) assert.equal(name in foreign,false,path);
      return Object.freeze({__proto__:null,global:foreign});
    }
  });
  Object.setPrototypeOf(host.createRealm,null);
  Object.freeze(host.createRealm);
  Object.defineProperty(ctx,"$262",{value:host});
  const same = ctx.assert.sameValue;
  ctx.assert.sameValue = new Proxy(same,{
    apply(fn,self,args) {
      assert.equal(count,1,path);
      assert.equal(ctx.g,foreign,path);
      assert.equal(foreign.eval,intrinsic,path);
      assert.equal(ctx.eval,local,path);
      assert.equal(self,ctx.assert,path);
      assert.equal(args.length,2,path);
      assert.equal(args[0],true,path);
      assert.equal(args[1],true,path);
      const out = Reflect.apply(fn,self,args);
      assert.equal(out,undefined,path);
      ++comparisons;
      return out;
    }
  });
  return result => {
    ctx.assert.sameValue = same;
    assert.equal(result,undefined,path);
    assert.equal(comparisons,spec.probes,path);
    assert.equal(count,1,path);
    assert.equal(ctx.eval,local,path);
    assert.equal(foreign.eval,intrinsic,path);
    assert.equal(ctx.g,foreign,path);
    // Additional witnesses use the original private constructor after
    // the Script has completed. They do not count as Script assertions.
    const sample = new Script("([f, new f(f), new f(g.eval), new f(undefined)])")
      .runInContext(ctx,{timeout:1000});
    const f = sample[0];
    assert.equal(typeof f,"function",path);
    assert.equal(f.length,1,path);
    assert.equal(f.name,"",path);
    assert.equal(Object.getPrototypeOf(f),foreign.Function.prototype,path);
    assert.equal(Object.getPrototypeOf(f.prototype),foreign.Object.prototype,path);
    assert.equal(f.prototype.constructor,f,path);
    assert.equal("accept" in f.prototype,false,path);
    const seen = new Set();
    for (let j=1;j<4;++j) {
      const o = sample[j];
      assert.ok(!seen.has(o),path);
      seen.add(o);
      assert.equal(Object.getPrototypeOf(o),f.prototype,path);
      assert.equal(Reflect.ownKeys(o).length,1,path);
      const d = Object.getOwnPropertyDescriptor(o,"accept");
      assert.equal(d.value,j===1,path);
      assert.equal(d.writable,true,path);
      assert.equal(d.configurable,true,path);
      assert.equal(d.enumerable,true,path);
    }
    for (const key of ["$262","assert","accept","f","g"]) assert.equal(key in foreign,false,path);
    assert.equal("accept" in ctx,false,path);
  };
});
