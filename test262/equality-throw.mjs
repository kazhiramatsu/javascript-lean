import assert from "node:assert/strict";
import { bindings, makeObserver, noFailure } from "./try-flow.mjs";
import { pinned } from "./function-checked.mjs";

const cases = new Map([
  ["test/language/expressions/strict-does-not-equals/S11.9.5_A2.4_T2.js",{"sha256":"01769583869c248ac5233352e8824996737fb89f94248561a1d72fb0d7e38b69","profile":"equalityThrow","kind":"callDifferent","probes":0}],
  ["test/language/expressions/strict-does-not-equals/S11.9.5_A8_T5.js",{"sha256":"e565ba8abdd6f63bfb5746e4973adbc812d4dfc20831f47bf26d0e3f91f8d379","profile":"equalityThrow","kind":"literalDifferent","probes":0}],
  ["test/language/expressions/strict-equals/S11.9.4_A2.4_T2.js",{"sha256":"e7c7a9c9c867d4aff0b7b8bc7bd20fc714e0cae51af1203a2cf52abad5111b83","profile":"equalityThrow","kind":"callEqual","probes":0}],
  ["test/language/expressions/strict-equals/S11.9.4_A8_T5.js",{"sha256":"f8a1005914836645ae18fb676f84027d51908e7e3db9752ea65583d8435813b3","profile":"equalityThrow","kind":"literalEqual","probes":0}],
]);

const profiles = new Map([["equalityThrow",{flags:[],modes:["sloppy","strict"]}]]);
export const { verifyEval, requireSource, trace } = pinned(cases,profiles);

const names = ["x","y","e"];

function instrument(ctx,path) {
  const events = [], clear = noFailure(ctx,path);
  for (const name of ["x","y"]) {
    let saved;
    Object.defineProperty(ctx,name,{
      configurable:true,
      set(fn) {
        assert.equal(saved,undefined,path);
        events.push(["store",name]);
        saved = new Proxy(fn,{
          apply(target,self,args) {
            events.push(["call",name]);
            assert.equal(args.length,0,path);
            assert.equal(self,undefined,path);
            try { return Reflect.apply(target,self,args); }
            catch (e) { events.push(["throw",e]); throw e; }
          }
        });
      },
      get() { events.push(["get",name]); return saved; }
    });
  }
  return result => {
    assert.equal(result,undefined,path);
    clear();
    assert.deepEqual(events,[["store","x"],["store","y"],["get","x"],["call","x"],["throw","x"]],path);
    assert.equal("e" in ctx,false,path);
  };
}

export const equalityThrow = makeObserver(cases,(ctx,row,mode,spec,source) => {
  requireSource(row,spec,source);
  const {path} = row, clear = noFailure(ctx,path);
  const calls = spec.kind.startsWith("call"), proto = ctx.Function.prototype;
  for (const name of names) assert.equal(name in ctx,false,path);
  return result => {
    assert.equal(result,undefined,path);
    clear();
    const saved = new Map();
    if (calls) {
      for (const name of ["x","y"]) {
        const fn = ctx[name];
        assert.equal(typeof fn,"function",path);
        assert.equal(Object.getPrototypeOf(fn),proto,path);
        assert.equal(fn.name,name,path);
        assert.equal(fn.length,0,path);
        saved.set(name,fn);
      }
      assert.notEqual(ctx.x,ctx.y,path);
    }
    bindings(ctx,path,names,saved);
    if (calls) trace(row,mode,spec,source,t => instrument(t,path));
  };
});
