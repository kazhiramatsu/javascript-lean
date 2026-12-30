import assert from "node:assert/strict";
import { Script } from "node:vm";
import { scriptContext } from "./realm.mjs";
import { pinned } from "./function-checked.mjs";
import { makeObserver } from "./try-flow.mjs";

const local = "functionClassThrow";
const cross = "functionClassThrowRealm";
const cases = new Map([
  ["test/built-ins/Function/internals/Call/class-ctor-realm.js", {"sha256":"c4c3528193adef8fa55841e19930d9dbdf897a52a58a913089f200571f875732","profile":"functionClassThrowRealm","kind":"default","probes":1,"dynamic":true,"source":"(class {})"}],
  ["test/built-ins/Function/internals/Call/class-ctor.js", {"sha256":"94f54fd0421b42f69b6eaaf8d30146a2cf618a578dcebb01279b2c1404902a9d","profile":"functionClassThrow","kind":"default","probes":1,"dynamic":false,"source":null}],
  ["test/built-ins/Function/internals/Construct/derived-return-val-realm.js", {"sha256":"a05fb93539567867e979edc288a214d9e8582e1fa6724c50e54239043c0463d9","profile":"functionClassThrowRealm","kind":"primitive","probes":1,"dynamic":true,"source":"0, class extends Object {  constructor() {    return null;  }}"}],
  ["test/built-ins/Function/internals/Construct/derived-this-uninitialized-realm.js", {"sha256":"297dc701fdcb604fba0f218863528f7ea7ecbf04fbbf7e90cf9ed8d5d52de1d8","profile":"functionClassThrowRealm","kind":"uninitialized","probes":1,"dynamic":true,"source":"(class C extends Object {  constructor() {}});"}]
]);
const gate = pinned(cases, new Map([
  [local,{flags:[],modes:["sloppy","strict"]}],
  [cross,{flags:[],modes:["sloppy","strict"]}]
]));

// Register in preflight only. Main Scripts never need string compilation.
export function preflight(row,profile,harness) {
  if (profile !== local && profile !== cross) return false;
  assert.deepEqual(row.features,profile === local ? ["class"] : ["cross-realm","class"],row.path);
  assert.equal(gate.verifyEval(row,profile,harness),profile === cross,row.path);
  return true;
}

const observeProfile = profile => makeObserver(
  new Map([...cases].filter(([,spec])=>spec.profile === profile)),(ctx,row,mode,spec,source) => {
  const { path } = row;
  gate.requireSource(row,spec,source);
  const label = path + " [" + mode + "]";
  const original = ctx.assert.throws;
  const read = name => new Script(name).runInContext(ctx,{timeout:1000});
  const invocation = spec.kind === "default";
  const remote = spec.profile === cross;
  let created = 0, evaluated = 0, attempts = 0, entered = 0;
  let foreign, intrinsic, generated, caught;
  for (const id of ["$262","C","TE","realm"]) assert.equal(id in ctx,false,label);

  if (remote) {
    const host = Object.freeze({
      __proto__: null,
      createRealm(...args) {
        assert.equal(this,host,label);
        assert.equal(args.length,0,label);
        assert.equal(++created,1,label);
        assert.equal(attempts,0,label);
        const fresh = scriptContext({codeGeneration:{strings:true,wasm:false}});
        foreign = new Script("globalThis").runInContext(fresh,{timeout:1000});
        for (const id of ["Object","TypeError","ReferenceError","Function","eval"]) {
          assert.equal(typeof foreign[id],"function",label);
          assert.notEqual(foreign[id],ctx[id],label);
        }
        for (const id of ["$262","assert","C","TE","realm"]) assert.equal(id in foreign,false,label);
        intrinsic = foreign.eval;
        foreign.eval = new Proxy(intrinsic,{
          apply(fn,self,params) {
            assert.equal(++evaluated,1,label);
            assert.equal(attempts,0,label);
            assert.equal(self,foreign,label);
            assert.equal(params.length,1,label);
            assert.equal(params[0],spec.source,label);
            generated = Reflect.apply(fn,self,params);
            assert.equal(typeof generated,"function",label);
            return generated;
          }
        });
        return Object.freeze({__proto__:null,global:foreign});
      }
    });
    Object.setPrototypeOf(host.createRealm,null);
    Object.freeze(host.createRealm);
    Object.defineProperty(ctx,"$262",{value:host});
  }

  ctx.assert.throws = new Proxy(original,{
    apply(fn,self,args) {
      assert.equal(++attempts,1,label);
      assert.equal(self,ctx.assert,label);
      assert.equal(args.length,2,label);
      assert.equal(created,Number(remote),label);
      assert.equal(evaluated,Number(remote),label);
      const owner = remote ? foreign : ctx;
      const target = read("C");
      if (remote) assert.equal(target,generated,label);
      if (remote && invocation) assert.equal(read("TE"),foreign.TypeError,label);
      assert.equal(Object.getPrototypeOf(target),invocation ? owner.Function.prototype : owner.Object,label);
      assert.equal(Object.getPrototypeOf(target.prototype),owner.Object.prototype,label);
      assert.equal(target.prototype.constructor,target,label);
      const kind = spec.kind === "uninitialized" ? "ReferenceError" : "TypeError";
      const expected = (invocation ? owner : ctx)[kind];
      assert.equal(args[0],expected,label);
      const exercise = new Proxy(args[1],{
        apply(call,recv,params) {
          assert.equal(++entered,1,label);
          assert.equal(params.length,0,label);
          try {
            return Reflect.apply(call,recv,params);
          } catch (error) {
            caught = error;
            throw error;
          }
        }
      });
      let out;
      try {
        out = Reflect.apply(fn,self,[expected,exercise]);
      } catch (failure) {
        if (spec.kind === "uninitialized") {
          assert.equal(failure.constructor,ctx.Test262Error,label);
          assert.equal(failure.message,derivedFailure,label);
          assert.equal(caught.constructor,foreign.ReferenceError,label);
          assert.equal(Object.getPrototypeOf(caught),foreign.ReferenceError.prototype,label);
          assert.notEqual(caught.constructor,ctx.ReferenceError,label);
          assert.equal(Object.hasOwn(caught,"constructor"),false,label);
        }
        throw failure;
      }
      assert.equal(typeof caught,"object",label);
      assert.equal(Object.getPrototypeOf(caught),expected.prototype,label);
      assert.equal(Object.hasOwn(caught,"constructor"),false,label);
      assert.equal(caught.constructor,expected,label);
      if (remote) assert.notEqual(caught.constructor,(invocation ? ctx : foreign)[kind],label);
      return out;
    }
  });
  return result => {
    ctx.assert.throws = original;
    if (spec.kind === "uninitialized") {
      assert.equal(result.constructor,ctx.Test262Error,label);
      assert.equal(result.message,derivedFailure,label);
    } else assert.equal(result,undefined,label);
    assert.equal(attempts,spec.probes,label);
    assert.equal(entered,1,label);
    assert.equal(created,Number(remote),label);
    assert.equal(evaluated,Number(remote),label);
    if (remote) foreign.eval = intrinsic;
    assert.equal(Object.hasOwn(ctx,"C"),remote && !invocation,label);
  };
});

export const functionClassThrow = observeProfile(local);
export const functionClassThrowRealm = observeProfile(cross);

// GetThisBinding follows restoration of the caller in [[Construct]].
// Both pinned engines instead create this ReferenceError in the other realm.
export const derivedFiles = [...cases].filter(([,spec])=>spec.kind==="uninitialized").map(([path])=>path);
export const derivedConflict = path => derivedFiles.includes(path);
export const derivedFailure = "Expected a ReferenceError but got a different error constructor with the same name";

export function validateDerivedConflict(row,profile) {
  assert.equal(profile,cross,row.path);
  assert.ok(derivedConflict(row.path),row.path);
  assert.equal(row.sha256,cases.get(row.path).sha256,row.path);
  assert.deepEqual([row.phase,row.type,row.features,row.flags,row.includes,row.harness,row.modes],
    ["positive",null,["cross-realm","class"],[],[],["assert.js","sta.js"],["sloppy","strict"]],row.path);
}

export function observeDerivedConflict(row,profile,source,harness) {
  const {path} = row, spec = cases.get(path);
  validateDerivedConflict(row,profile);
  assert.equal(preflight(row,profile,harness),true,path);
  gate.requireSource(row,spec,source);
  const init = () => {
    const ctx = scriptContext({codeGeneration:{strings:false,wasm:false}});
    for (const name of row.harness) {
      new Script(harness.get(name),{filename:name}).runInContext(ctx,{timeout:1000});
    }
    return ctx;
  };
  for (const mode of row.modes) {
    const script = new Script((mode==="strict" ? '"use strict";\n' : "")+source,{filename:path});
    const fails = ctx => {
      let thrown;
      assert.throws(()=>script.runInContext(ctx,{timeout:1000}),err=>{
        thrown = err;
        return err.constructor===ctx.Test262Error && err.message===derivedFailure;
      },path);
      return thrown;
    };
    const first = init();
    let created = 0;
    const host = Object.freeze({createRealm() {
      assert.equal(++created,1,path);
      const global = scriptContext({codeGeneration:{strings:true,wasm:false}});
      return Object.freeze({global});
    }});
    Object.defineProperty(first,"$262",{value:host});
    fails(first);
    assert.equal(created,1,path);
    const ctx = init(), finish = functionClassThrowRealm.monitor(ctx,row,mode,spec,source);
    finish(fails(ctx));
  }
  return row.modes.length;
}
