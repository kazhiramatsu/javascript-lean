import assert from "node:assert/strict";
import { Script } from "node:vm";
import { makeObserver, noFailure } from "./try-flow.mjs";
import { pinned,select } from "./function-checked.mjs";
import { scriptContext } from "./realm.mjs";
import { literalProbes } from "./literal-probes.mjs";
import { expectData } from "./annex-eval-common.mjs";

const cases = new Map([
  ["test/language/expressions/new/ctorExpr-fn-ref-before-args-eval-fn-wrapup.js",{"sha256":"dd6f3665e5f5f7b2b45e7afcd13f53002fdcfe3d04d940d0154285b414485894","profile":"newCapture","kind":"local","probes":2}],
  ["test/language/expressions/new/ctorExpr-fn-ref-before-args-eval.js",{"sha256":"1334c5817c065567a79afe63ebdfcff4752633f7e101b43cd50cafdb0987d801","profile":"newCapture","kind":"global","probes":2}],
  ["test/language/expressions/new/ctorExpr-isCtor-after-args-eval-fn-wrapup.js",{"sha256":"7ebcfc5155d4fd6588321126d998627d9340379534e5759ee86d0664a6dcf12e","profile":"newCapture","kind":"primitive","probes":3}],
  ["test/language/expressions/new/ctorExpr-isCtor-after-args-eval.js",{"sha256":"9a5561d9c608ff9b0e8a59f3d8fc937a12b8b7a7c9eebd29608d62ab048eb414","profile":"newCapture","kind":"object","probes":2}],
  ["test/language/expressions/new/non-ctor-err-realm.js",{"sha256":"b8f4b1c28620281218180b77e50f6dd8ddfcaadf4a801cd778829c1d447ebf86","profile":"newCaptureRealm","kind":"foreign","probes":3}],
]);

const profiles = new Map([
  ["newCapture",{flags:[],modes:["sloppy","strict"]}],
  ["newCaptureRealm",{flags:[],modes:["sloppy","strict"]}],
]);
const {verifyEval,requireSource} = pinned(cases,profiles);
export {verifyEval};

function monitor(ctx,row,mode,spec,source) {
  requireSource(row,spec,source);
  const {path} = row;
  const probes = literalProbes(ctx,path);
  const clean = noFailure(ctx,path);
  const T = ctx.TypeError, A = ctx.Array;
  const local = ctx.parseInt;
  assert.equal("$262" in ctx,false,path);
  let realm,remote,count = 0;
  if (spec.kind === "foreign") {
    const api = Object.freeze({
      __proto__:null,
      createRealm(...args) {
        assert.equal(this,api,path);
        assert.equal(args.length,0,path);
        assert.equal(++count,1,path);
        const other = scriptContext({codeGeneration:{strings:false,wasm:false}});
        realm = new Script("globalThis").runInContext(other,{timeout:1000});
        remote = realm.parseInt;
        assert.notEqual(realm,ctx,path);
        assert.notEqual(realm.TypeError,T,path);
        assert.notEqual(realm.TypeError.prototype,T.prototype,path);
        assert.notEqual(remote,local,path);
        assert.equal(Object.getPrototypeOf(remote),realm.Function.prototype,path);
        assert.equal(Object.hasOwn(remote,"prototype"),false,path);
        return Object.freeze({__proto__:null,global:realm});
      }
    });
    Object.setPrototypeOf(api.createRealm,null);
    Object.freeze(api.createRealm);
    Object.defineProperty(ctx,"$262",{value:api});
  }
  function slot(k,v) {expectData(path,ctx,k,v,true,true,false);}
  return result => {
    assert.equal(result,undefined,path);
    assert.equal(ctx.TypeError,T,path);
    assert.equal(ctx.Array,A,path);
    assert.equal(count,spec.kind==="foreign" ? 1 : 0,path);
    switch (spec.kind) {
      case "global":
      case "local":
        probes.same(1);
        probes.same(42);
        if (spec.kind==="global") {
          slot("x",1);
          slot("result",ctx.result);
          expectData(path,ctx.result,"foo",42,true,true,true);
          const proto = Object.getPrototypeOf(ctx.result);
          assert.equal(Object.getPrototypeOf(proto),ctx.Object.prototype,path);
          const ctor = proto.constructor;
          expectData(path,proto,"constructor",ctor,true,false,true);
          expectData(path,ctor,"prototype",proto,true,false,false);
          expectData(path,ctor,"name","x",false,false,true);
        } else {
          assert.equal("x" in ctx,false,path);
          assert.equal("result" in ctx,false,path);
          assert.equal(typeof ctx.fn,"function",path);
          slot("fn",ctx.fn);
        }
        break;
      case "primitive":
        probes.throws(T);
        probes.same(42);
        probes.same(39,"arguments evaluated before checking valid ctor");
        slot("ref",42);
        slot("argz",39);
        assert.equal("x" in ctx,false,path);
        break;
      case "object":
        probes.throws(T);
        probes.same(A);
        slot("x",A);
        break;
      case "foreign":
        probes.same("function");
        probes.throws(T,"production including Arguments");
        probes.throws(T,"production eliding Arguments");
        slot("otherParseInt",remote);
        assert.equal(remote,realm.parseInt,path);
        assert.equal(ctx.parseInt,local,path);
        break;
      default: assert.fail(path);
    }
    probes.finish(spec.probes);
    clean();
  };
}

export const newCapture = makeObserver(select(cases,"newCapture"),monitor);
export const newCaptureRealm = makeObserver(select(cases,"newCaptureRealm"),monitor);
