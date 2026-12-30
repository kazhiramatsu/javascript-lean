import assert from "node:assert/strict";
import { makeObserver, noFailure } from "./try-flow.mjs";
import { pinned, select } from "./function-checked.mjs";

const cases = new Map([
  ["test/built-ins/AggregateError/newtarget-is-undefined.js",{"sha256":"cf9b9a146734ca947d78490b6b3b2a51ea64bd819cead2d691a0771823ede18d","kind":"call","probes":2,"profile":"aggregateTarget"}],
  ["test/built-ins/AggregateError/newtarget-proto-custom.js",{"sha256":"ae9d0ee0af3557195dd0fb1d61c858ab2a9f3adbe3f736057a4ab2730d6965de","kind":"custom","probes":2,"profile":"aggregateTarget"}],
  ["test/built-ins/AggregateError/newtarget-proto-fallback.js",{"sha256":"efa50936d077637ad43f2a043e07ba3a6c305906ed31257d61083658a5df4280","kind":"fallback","probes":8,"profile":"aggregateTargetEval","dynamic":true}],
  ["test/built-ins/AggregateError/newtarget-proto.js",{"sha256":"15851697371840b323cca65a115ef6b1cc9355de7f7ad76389cc70766672c0d9","kind":"ordinary","probes":1,"profile":"aggregateTarget"}],
]);

const both = {flags:[],modes:["sloppy","strict"]};
const gate = pinned(cases,new Map([["aggregateTarget",both],["aggregateTargetEval",both]]));
export const { permitsEval, verifyEval, requireSource } = gate;

function inspectError(value,parent,message,arrayProto,seen,path) {
  assert.equal(Object.getPrototypeOf(value),parent,path);
  assert.ok(!seen.has(value),path);
  seen.add(value);
  assert.ok(!Object.hasOwn(value,"cause"),path);
  const errors = Object.getOwnPropertyDescriptor(value,"errors");
  assert.ok(errors && Array.isArray(errors.value),path);
  assert.equal(Object.getPrototypeOf(errors.value),arrayProto,path);
  assert.equal(errors.value.length,0,path);
  assert.ok(!seen.has(errors.value),path);
  seen.add(errors.value);
  assert.deepEqual(errors,{value:errors.value,writable:true,enumerable:false,configurable:true},path);
  assert.deepEqual(Object.getOwnPropertyDescriptor(value,"message"),message === undefined ?
    undefined : {value:message,writable:true,enumerable:false,configurable:true},path);
}

// Unmodified original and this instrumented run use separate fresh realms.
// Proxy and reflection hooks are installed only for the two proxy profiles.
function traceNewTargets(row,mode,spec,source) {
  const {path} = row, loop = spec.kind === "fallback";
  gate.trace(row,mode,spec,source,ctx => {
    const E = ctx.AggregateError, proto = E.prototype;
    const ProxyCtor = ctx.Proxy, arrayProto = ctx.Array.prototype;
    const array = Array.isArray, get = Object.getPrototypeOf;
    const seen = new Set(), log = [], received = [];
    let owner, current;
    ctx.Proxy = new Proxy(ProxyCtor,{
      construct(fn,args) {
        assert.equal(args.length,2,path);
        const [target,handler] = args;
        assert.equal(typeof target,"function",path);
        assert.equal(get(target),ctx.Function.prototype,path);
        if (!owner) owner = target;
        assert.equal(owner,target,path);
        const old = Object.getOwnPropertyDescriptor(target,"prototype");
        assert.ok(old && old.writable && !old.configurable,path);
        assert.ok(!seen.has(handler),path);
        seen.add(handler);
        let proxy;
        handler.get = new Proxy(handler.get,{
          apply(f,self,trapArgs) {
            assert.equal(self,handler,path);
            assert.equal(trapArgs.length,3,path);
            assert.equal(trapArgs[0],target,path);
            assert.equal(trapArgs[1],"prototype",path);
            assert.equal(trapArgs[2],proxy,path);
            const v = Reflect.apply(f,self,trapArgs);
            if (loop) {
              const expected = [undefined,null,42,false,true,null,"string",proto];
              if (received.length === 5) assert.equal(typeof v,"symbol",path);
              else assert.equal(v,expected[received.length],path);
            } else {
              assert.equal(v,ctx.custom,path);
            }
            log.push("get");
            received.push(v);
            return v;
          }
        });
        proxy = Reflect.construct(fn,args);
        assert.ok(!seen.has(proxy),path);
        seen.add(proxy);
        current = proxy;
        log.push("proxy");
        return proxy;
      }
    });
    ctx.Reflect.construct = new Proxy(ctx.Reflect.construct,{
      apply(fn,self,args) {
        assert.equal(args.length,3,path);
        const [target,list,newTarget] = args;
        assert.equal(target,E,path);
        assert.ok(array(list) && list.length === 1 && array(list[0]) && list[0].length === 0,path);
        assert.ok(!seen.has(list) && !seen.has(list[0]) && list !== list[0],path);
        seen.add(list);
        seen.add(list[0]);
        assert.equal(current,newTarget,path);
        log.push("start");
        const result = Reflect.apply(fn,self,args);
        inspectError(result,loop ? proto : ctx.custom,undefined,arrayProto,seen,path);
        log.push("finish");
        return result;
      }
    });
    return out => {
      assert.equal(out,undefined,path);
      const n = loop ? 8 : 1;
      assert.equal(received.length,n,path);
      assert.deepEqual(log,Array.from({length:n},() => ["proxy","start","get","finish"]).flat(),path);
    };
  });
}

function monitor(ctx,row,mode,spec,source) {
  requireSource(row,spec,source);
  const {path} = row, end = noFailure(ctx,path);
  const E = ctx.AggregateError, proto = E.prototype, arrayProto = ctx.Array.prototype;
  const {kind} = spec, events = [];
  ctx.assert = new Proxy(ctx.assert,{
    apply(fn,self,args) {
      assert.equal(kind,"call",path);
      assert.equal(args.length,1,path);
      assert.equal(args[0],true,path);
      const result = Reflect.apply(fn,self,args);
      assert.equal(result,undefined,path);
      events.push("assert");
      return result;
    }
  });
  ctx.assert.sameValue = new Proxy(ctx.assert.sameValue,{
    apply(fn,self,args) {
      assert.equal(args.length,2,path);
      const expected = kind === "custom" ? (events.length === 0 ? ctx.custom : 42) : proto;
      assert.equal(args[0],expected,path);
      assert.equal(args[1],expected,path);
      const result = Reflect.apply(fn,self,args);
      assert.equal(result,undefined,path);
      events.push("same");
      return result;
    }
  });
  return out => {
    end();
    assert.equal(out,undefined,path);
    assert.deepEqual(events,kind === "call" ? ["same","assert"] : Array(spec.probes).fill("same"),path);
    if (kind !== "fallback") {
      const parent = kind === "custom" ? ctx.custom : proto;
      inspectError(ctx.obj,parent,kind === "call" ? "" : undefined,arrayProto,new Set(),path);
      if (kind === "custom") {
        assert.notEqual(parent,proto,path);
        assert.equal(parent.x,42,path);
        assert.equal(ctx.obj.x,42,path);
        assert.ok(!Object.hasOwn(ctx.obj,"x"),path);
      }
    }
    if (kind === "custom" || kind === "fallback") traceNewTargets(row,mode,spec,source);
  };
}

export const aggregateTarget = makeObserver(select(cases,"aggregateTarget"),monitor);
export const aggregateTargetEval = makeObserver(select(cases,"aggregateTargetEval"),monitor);
