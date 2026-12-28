import assert from "node:assert/strict";
import { sha256 } from "./inventory.mjs";

const cases = new Map([
  ["test/built-ins/Function/prototype/apply/get-index-abrupt.js", ["index","7bea34b072d88fa3583a055b994204dbd3c8eb7eb0c0d3709d12e720253adaf8"]],
  ["test/built-ins/Function/prototype/apply/get-length-abrupt.js", ["length","63deb173d11378cee9f7db224fc94661688f3252589a4cc0490a998bb53b51ab"]],
  ["test/built-ins/Reflect/apply/arguments-list-is-not-array-like-but-still-valid.js", ["rest","0031010c707d0d91e5836c0b903dbd3a2e2b52eb37cafd952f02e989d03c7d43"]],
  ["test/built-ins/Reflect/apply/arguments-list-is-not-array-like.js", ["reject","92d3a87fb642847706d2caf65e4f9e805c6b5879c5085b35b303c77b5ec6a959"]],
  ["test/built-ins/Reflect/apply/call-target.js", ["arguments","071466ecaa503686ca047b5a3ffb80bb10f1c77e9a09e84b67aa02c9259836b5"]],
  ["test/built-ins/Reflect/apply/return-target-call-result.js", ["result","8ac856d3a9029821f1f534b4a1047b71a1a50d4dd5ac970806e3601120b4248c"]],
]);

export function applyProfile(path) {
  const spec = cases.get(path);
  if (spec) return spec[0] === "rest" ? "applyEffectsRest" : "applyEffects";
}

export function applyMetadata(row,profile) {
  const {path} = row;
  assert.ok(profile && profile === applyProfile(path),path);
  const [kind,digest] = cases.get(path);
  const includes = kind === "rest" ? ["compareArray.js"] : [];
  const features = kind === "rest" || kind === "reject" ? ["Reflect","arrow-function","Symbol"] :
    path.includes("/Reflect/") ? ["Reflect"] : [];
  assert.deepEqual([row.sha256,row.phase,row.type,row.flags,row.modes,row.features,row.includes,row.harness],
    [digest,"positive",null,[],["sloppy","strict"],features,includes,["assert.js","sta.js",...includes]],path);
  return kind;
}

// Run in a second realm only after the unmodified test passed. Proxy
// the argument object to distinguish Get from HasProperty. A getter
// still receives its original receiver. A different proxy observes
// whether Call occurred, including calls whose return value is unused.
export function applyPlan(row,profile,source) {
  const kind = applyMetadata(row,profile);
  const {path} = row;
  assert.equal(sha256(source),row.sha256,path);
  return ctx => {
    const direct = kind === "length" || kind === "index";
    const rest = kind === "rest";
    const events = [];
    const hooks = (fn,self,array,perform) => {
      const event = {keys:[],calls:0};
      events.push(event);
      const wrapped = new Proxy(fn,{
        apply(original,receiver,args) {
          assert.equal(event.calls++,0,path);
          assert.equal(receiver,self,path);
          event.args = Array.from(args);
          event.result = Reflect.apply(original,receiver,args);
          return event.result;
        },
      });
      const invalid = array === null || !["object","function"].includes(typeof array);
      const input = invalid ? array : new Proxy(array,{
        has() { assert.fail("unexpected HasProperty in " + path); },
        get(obj,key) {
          event.keys.push(key);
          try {
            return Reflect.get(obj,key,obj);
          } catch (e) {
            event.error = e;
            throw e;
          }
        },
      });
      try {
        const result = perform(wrapped,self,input);
        assert.equal(event.calls,1,path);
        assert.equal(result,event.result,path);
        if (rest) {
          const ctor = [ctx.Function,ctx.Object,ctx.Number,ctx.Boolean][events.length-1];
          assert.equal(Object.getPrototypeOf(array),ctor.prototype,path);
          assert.equal(Object.getPrototypeOf(result),ctx.Array.prototype,path);
          assert.deepEqual(Array.from(result),[undefined],path);
        }
        return result;
      } catch (e) {
        assert.equal(event.calls,0,path);
        assert.equal(Object.getPrototypeOf(e),invalid ? ctx.TypeError.prototype : ctx.Test262Error.prototype,path);
        if (!invalid) assert.equal(e,event.error,path);
        throw e;
      }
    };
    if (direct) {
      ctx.Function.prototype.apply = new Proxy(ctx.Function.prototype.apply,{
        apply(builtin,fn,params) {
          if (params[1] !== ctx.arrayLike) return Reflect.apply(builtin,fn,params);
          assert.equal(params[0],null,path);
          return hooks(fn,...params,(f,s,a) => Reflect.apply(builtin,f,[s,a]));
        },
      });
    } else {
      ctx.Reflect.apply = new Proxy(ctx.Reflect.apply,{
        apply(builtin,that,params) {
          const [fn,self,array] = params;
          return hooks(fn,self,array,(f,s,a) => Reflect.apply(builtin,that,
            params.length === 2 ? [f,s] : [f,s,a]));
        },
      });
    }
    return () => {
      const expected = kind === "index" ? [["length","0","1"]] :
        kind === "length" || kind === "result" ? [["length"]] :
        kind === "arguments" ? [["length","0","1","2","3"]] :
        rest ? Array.from({length:4},()=>["length","0"]) :
        [["length"],...Array.from({length:9},()=>[])];
      assert.deepEqual(events.map(e => e.keys),expected,path);
      for (const e of events) assert.equal(e.calls,direct || kind === "reject" ? 0 : 1,path);
      if (kind === "result") assert.equal(events[0].result,ctx.o,path);
      if (kind === "arguments") {
        assert.deepEqual(events[0].args,["arg1",2,undefined,null],path);
        assert.equal(ctx.results.thisArg,ctx.o,path);
      }
      if (rest) for (const e of events) assert.deepEqual(e.args,[undefined],path);
    };
  };
}
