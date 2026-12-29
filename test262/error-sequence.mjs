import assert from "node:assert/strict";
import { makeObserver } from "./try-flow.mjs";
import { pinned, select, scripts } from "./function-checked.mjs";

const cases = new Map([
  ["test/built-ins/AggregateError/message-tostring-abrupt-symbol.js",{"sha256":"d07529461fb3e9ca53bb6d0bc5da2d4a730fce7f8d4fe20b27965faacf17eee4","kind":"symbol","probes":2,"profile":"errorSequence"}],
  ["test/built-ins/AggregateError/message-tostring-abrupt.js",{"sha256":"ecd15a9e51445934d009e1570e67d3cb099f4e98b2c517bb178404993d71e1bb","kind":"coerce","probes":3,"profile":"errorSequence"}],
  ["test/built-ins/Error/cause_abrupt.js",{"sha256":"df67ea4415b8fbc61538e9d89eb2e78c950ff20aae5d35087a9beaf645694593","kind":"presence","probes":2,"profile":"errorSequence"}],
  ["test/built-ins/Error/constructor.js",{"sha256":"076281339c813dd127fe5a92d490762d637dc4f29e0e69f24374d88355049dc6","kind":"order","probes":1,"profile":"errorSequenceArray"}],
]);

const mode = {flags:[],modes:["sloppy","strict"]};
const main = pinned(cases,new Map([["errorSequence",mode]]));
const compare = pinned(cases,new Map([
  ["errorSequenceArray",{ ...mode, includes:["compareArray.js"] }],
]),new Map([...scripts,["compareArray.js","3330423fe116cd96db70077d194471319ae9767ba1c8e2f73d7c133c5204509d"]]));
function gate(profile) {
  return profile === "errorSequenceArray" ? compare : main;
}
export function verifyEval(row,profile,harness) {
  return gate(profile).verifyEval(row,profile,harness);
}
export function requireSource(row,spec,source) {
  gate(spec.profile).requireSource(row,spec,source);
}

const pushes = ["toString","cause"];
const effects = {
  presence:["has","get"],
  order:["toString","get"],
  coerce:["exotic","toString","valueOf"],
  symbol:["exotic"]
};

function traceSequence(row,mode,spec,source) {
  const {kind} = spec;
  const {path} = row;
  gate(spec.profile).trace(row,mode,spec,source,ctx => {
    const events = [], seen = new Set();
    let calls = 0, exited = 0, touched = 0, caught;
    function intercept(receiver,method,key,argsCheck) {
      assert.equal(typeof method,"function",path);
      return new Proxy(method,{
        apply(fn,self,args) {
          assert.equal(self,receiver,path);
          if (argsCheck) argsCheck(args);
          else assert.equal(args.length,0,path);
          assert.equal(key,effects[kind][events.length],path);
          events.push(key);
          try {
            const result = Reflect.apply(fn,self,args);
            if (kind === "order") {
              assert.equal(result,key === "get" ? ctx.cause : ctx.message,path);
              assert.deepEqual([...ctx.sequence],pushes.slice(0,events.length),path);
            } else {
              assert.equal(kind,"symbol",path);
              assert.equal(typeof result,"symbol",path);
            }
            return result;
          } catch (e) {
            assert.equal(Object.getPrototypeOf(e),ctx.Test262Error.prototype,path);
            caught = e;
            throw e;
          }
        }
      });
    }

    if (kind === "presence") {
      ctx.Proxy = new Proxy(ctx.Proxy,{
        construct(fn,args,target) {
          const [subject,handler] = args;
          assert.equal(args.length,2,path);
          assert.deepEqual(Reflect.ownKeys(subject),[],path);
          handler.has = intercept(handler,handler.has,"has",a => {
            assert.equal(a.length,2,path);
            assert.equal(a[0],subject,path);
            assert.equal(a[1],"cause",path);
          });
          // A failing presence check must not attempt Get.
          handler.get = () => { touched++; assert.fail(path); };
          return Reflect.construct(fn,args,target);
        }
      });
    }
    function getter(options) {
      const d = Object.getOwnPropertyDescriptor(options,"cause");
      assert.equal(typeof d.get,"function",path);
      Object.defineProperty(options,"cause",{ ...d, get:intercept(options,d.get,"get") });
    }
    const aggregate = kind === "symbol" || kind === "coerce";
    const name = aggregate ? "AggregateError" : "Error";
    ctx[name] = new Proxy(ctx[name],{
      construct(fn,args,target) {
        const index = calls++;
        assert.equal(exited,index,path);
        assert.equal(args.length,2,path);
        caught = undefined;
        const [x,y] = args;
        if (aggregate) {
          assert.equal(y,ctx["case"+(index+1)],path);
          assert.equal(Array.isArray(x),true,path);
          assert.equal(x.length,0,path);
          Object.defineProperty(x,Symbol.iterator,{ get() { touched++; assert.fail(path); } });
          if (typeof y === "symbol") {
            assert.equal(kind,"symbol",path);
            assert.equal(index,0,path);
          } else {
            const exotic = Symbol.toPrimitive;
            if (typeof y[exotic] === "function") y[exotic] = intercept(y,y[exotic],"exotic",a => {
              assert.deepEqual([...a],["string"],path);
            });
            for (const k of ["toString","valueOf"]) {
              if (typeof y[k] === "function") y[k] = intercept(y,y[k],k);
            }
          }
        } else if (kind === "order") {
          x.toString = intercept(x,x.toString,"toString");
          getter(y);
        } else {
          assert.equal(x,ctx.message,path);
          assert.equal(y,ctx.options,path);
          if (index === 1) getter(y);
        }
        let result;
        try {
          result = Reflect.construct(fn,args,target);
        } catch (e) {
          const expected = kind === "symbol" ? ctx.TypeError : ctx.Test262Error;
          assert.equal(Object.getPrototypeOf(e),expected.prototype,path);
          if (kind !== "symbol") assert.equal(caught,e,path);
          if (kind === "presence") assert.equal(e.message,["HasProperty","Get Cause"][index],path);
          assert.ok(!seen.has(e),path);
          seen.add(e);
          exited++;
          throw e;
        }
        assert.equal(kind,"order",path);
        assert.equal(result.message,ctx.message,path);
        assert.equal(result.cause,ctx.cause,path);
        exited++;
        return result;
      }
    });
    return output => {
      assert.equal(output,undefined,path);
      assert.equal(calls,spec.probes,path);
      assert.equal(exited,calls,path);
      assert.equal(touched,0,path);
      assert.deepEqual(events,effects[kind],path);
    };
  });
}

function monitor(ctx,row,mode,spec,source) {
  requireSource(row,spec,source);
  const {path} = row;
  let probes = 0;
  const compare = spec.kind === "order";
  const key = compare ? "compareArray" : "throws";
  ctx.assert[key] = new Proxy(ctx.assert[key],{
    apply(fn,self,args) {
      assert.equal(args.length,3,path);
      if (compare) {
        assert.equal(args[0],ctx.sequence,path);
        assert.deepEqual([...args[0]],pushes,path);
        assert.deepEqual([...args[1]],pushes,path);
      } else {
        assert.equal(args[0],spec.kind === "symbol" ? ctx.TypeError : ctx.Test262Error,path);
        assert.equal(typeof args[1],"function",path);
      }
      assert.equal(typeof args[2],"string",path);
      const result = Reflect.apply(fn,self,args);
      probes++;
      return result;
    }
  });
  return out => {
    assert.equal(out,undefined,path);
    assert.equal(probes,spec.probes,path);
    traceSequence(row,mode,spec,source);
  };
}
export const errorSequence = makeObserver(select(cases,"errorSequence"),monitor);
export const errorSequenceArray = makeObserver(select(cases,"errorSequenceArray"),monitor);
