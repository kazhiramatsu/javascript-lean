import assert from "node:assert/strict";
import { makeObserver, noFailure } from "./try-flow.mjs";
import { literalProbes } from "./literal-probes.mjs";
import { pinned, select, scripts } from "./function-checked.mjs";

const cases = new Map([
  ["test/built-ins/Atomics/pause/not-a-constructor.js",{"sha256":"9c0adeb1e7983766d76e53f4855e7c9fd590abda72944783f10ea7e8e2dcd345","profile":"atomicPauseConstructor","kind":"constructor","probes":2}],
  ["test/built-ins/Atomics/pause/returns-undefined.js",{"sha256":"993a354362bbc725a27c5428301f38311ac2fe26e303e45181bd1026877dfe39","profile":"atomicPause","kind":"call","probes":1}],
]);

const call="atomicPause", constructor="atomicPauseConstructor";
const guards=new Map([call,constructor].map(profile=>{
  const helpers=new Map(scripts), includes=[];
  if (profile===constructor) {
    helpers.set("isConstructor.js","68e1a3e4565a8d33ea7fc918627fbbf446bcf14d7a939777616b2b545a5e7d32");
    includes.push("isConstructor.js");
  }
  return [profile,pinned(select(cases,profile),
    new Map([[profile,{flags:[],modes:["sloppy","strict"],includes}]]),helpers)];
}));

export function verifyEval(row,profile,harness) {
  return guards.get(profile)?.verifyEval(row,profile,harness) ?? false;
}
export function permitsEval(row,profile) {
  return guards.get(profile)?.permitsEval(row,profile) ?? false;
}


function watch(ctx,path,spec) {
  const checks=literalProbes(ctx,path), clean=noFailure(ctx,path);
  const error=ctx.TypeError, pause=ctx.Atomics.pause;
  assert.equal(typeof pause,"function",path);
  return result => {
    assert.equal(result,undefined,path);
    clean();
    if (spec.profile===call) {
      checks.same(undefined,"Atomics.pause returns undefined");
    } else {
      checks.same(false,"isConstructor(Atomics.pause) must return false");
      checks.throws(error);
    }
    checks.finish(spec.probes);
  };
}

function inspect(ctx,path,spec) {
  const finish=watch(ctx,path,spec);
  const error=ctx.TypeError, pause=ctx.Atomics.pause;
  const events=[];
  if (spec.profile===call) {
    ctx.Atomics.pause=new Proxy(pause,{
      apply(fn,self,args) {
        assert.equal(self,ctx.Atomics,path);
        assert.equal(args.length,0,path);
        const value=Reflect.apply(fn,self,args);
        assert.equal(value,undefined,path);
        events.push("call");
        return value;
      }
    });
  } else {
    Object.defineProperty(ctx.Atomics,"pause",{
      configurable:true,
      get() {
        assert.equal(this,ctx.Atomics,path);
        events.push("read");
        return pause;
      }
    });
    ctx.Reflect.construct=new Proxy(ctx.Reflect.construct,{
      apply(fn,self,args) {
        assert.equal(self,ctx.Reflect,path);
        assert.equal(args.length,3,path);
        assert.equal(typeof args[0],"function",path);
        assert.equal(args[0].length,0,path);
        assert.equal(Object.hasOwn(args[0],"prototype"),true,path);
        assert.equal(Object.getPrototypeOf(args[1]),ctx.Array.prototype,path);
        assert.equal(args[1].length,0,path);
        assert.equal(args[2],pause,path);
        try { Reflect.apply(fn,self,args); }
        catch (e) {
          assert.equal(Object.getPrototypeOf(e),error.prototype,path);
          events.push("rejected");
          throw e;
        }
        assert.fail(path);
      }
    });
    ctx.isConstructor=new Proxy(ctx.isConstructor,{
      apply(fn,self,args) {
        assert.equal(args.length,1,path);
        assert.equal(args[0],pause,path);
        const value=Reflect.apply(fn,self,args);
        assert.equal(value,false,path);
        events.push("false");
        return value;
      }
    });
  }
  return result=>{
    finish(result);
    assert.deepEqual(events,spec.profile===call ? ["call"] :
      ["read","rejected","false","read"],path);
  };
}

function monitor(ctx,row,mode,spec,source) {
  const guard=guards.get(spec.profile);
  guard.requireSource(row,spec,source);
  const finish=watch(ctx,row.path,spec);
  return result=>{
    finish(result);
    guard.trace(row,mode,spec,source,fresh=>inspect(fresh,row.path,spec));
  };
}

export const atomicPause=makeObserver(select(cases,call),monitor);
export const atomicPauseConstructor=makeObserver(select(cases,constructor),monitor);
