import assert from "node:assert/strict";
import { makeObserver, noFailure, counters } from "./try-flow.mjs";
import { pinned } from "./function-checked.mjs";
import { expectData } from "./annex-eval-common.mjs";
import { literalProbes } from "./literal-probes.mjs";

const cases = new Map([
  ["test/language/expressions/call/eval-err-args.js",{"sha256":"18b6654d706e02ecd0f680010e3323c2158894c769165411e8855289d6983634","profile":"evalArguments","kind":"abrupt","probes":1}],
  ["test/language/expressions/call/eval-first-arg.js",{"sha256":"a643cb2ead4f102ce95472d69db5ccaa61a8fbedf4c95a26c46ece483a5042fa","profile":"evalArguments","kind":"first","probes":1,"dynamic":true}],
  ["test/language/expressions/call/eval-no-args.js",{"sha256":"125fce4f6333708484486d6718827dde9352fdb46b428d88d6d7a5773228e976","profile":"evalArguments","kind":"empty","probes":1,"dynamic":true}],
  ["test/language/expressions/call/eval-spread-empty-leading.js",{"sha256":"cf5223e3010a7abea82fe7f0b24c8b2746fce1bcabdd27b1777382fd5afd8b38","profile":"evalArguments","kind":"leading","probes":3,"dynamic":true}],
  ["test/language/expressions/call/eval-spread-empty-trailing.js",{"sha256":"2b450001e579ddec3ce1a038c0616895b08946a48a515bde58ac1e4208ebc4d0","profile":"evalArguments","kind":"trailing","probes":3,"dynamic":true}],
  ["test/language/expressions/call/eval-spread-empty.js",{"sha256":"9579caf22073a998b319be2aca4398330e6b13cfd807f89318f84c06905a9294","profile":"evalArguments","kind":"exhausted","probes":2,"dynamic":true}],
  ["test/language/expressions/call/eval-spread.js",{"sha256":"00323d72969c804b8093dbe36a8772af23c57d881ca9621f639edf15849af028","profile":"evalArguments","kind":"spread","probes":3,"dynamic":true}],
]);

const profiles = new Map([["evalArguments",{flags:[],modes:["sloppy","strict"]}]]);
export const { verifyEval, permitsEval, requireSource, trace } = pinned(cases,profiles);

// Keep the intrinsic eval unchanged. Replacing it by a Proxy would
// switch the route from direct evaluation to an ordinary call.
function iteratorTrace(t,path,kind) {
  const events = [];
  const pair = kind === "spread";
  const steps = pair ? 3 : 1;
  const numbers = [["set","nextCount",0]];
  for (let i = 0; i < steps; i++) {
    numbers.push(["get","nextCount",i],["set","nextCount",i+1]);
  }
  numbers.push(["get","nextCount",steps]);
  const verify = counters(t,path,["nextCount"],numbers);
  let it;
  Object.defineProperty(t.Object.prototype,Symbol.iterator,{
    configurable:true,
    set(method) {
      assert.equal(typeof method,"function",path);
      assert.equal(Object.getPrototypeOf(this),t.Object.prototype,path);
      assert.equal(it,undefined,path);
      it = this;
      delete t.Object.prototype[Symbol.iterator];
      Object.defineProperty(it,Symbol.iterator,{
        configurable:true,writable:true,enumerable:true,
        value:new Proxy(method,{
          apply(fn,self,args) {
            assert.equal(self,it,path);
            assert.equal(args.length,0,path);
            events.push("iterator");
            const iterator = Reflect.apply(fn,self,args);
            iterator.next = new Proxy(iterator.next,{
              apply(advance,receiver,values) {
                assert.equal(receiver,iterator,path);
                assert.equal(values.length,0,path);
                const i = events.length-1;
                const out = Reflect.apply(advance,receiver,values);
                assert.equal(out.done,i === steps-1,path);
                assert.equal(out.value,i === steps-1 ? undefined : "x = "+(i+1)+";",path);
                events.push(out.done ? "done" : out.value);
                return out;
              }
            });
            return iterator;
          }
        })
      });
    }
  });
  return () => {
    assert.equal(it,t.iter,path);
    assert.deepEqual(events,pair ? ["iterator","x = 1;","x = 2;","done"] : ["iterator","done"],path);
    verify();
  };
}

function monitor(ctx,row,mode,spec,source) {
  requireSource(row,spec,source);
  const {path} = row;
  const {kind} = spec;
  const probes = literalProbes(ctx,path);
  const clean = noFailure(ctx,path);
  const localEval = ctx.eval;
  const error = ctx.ReferenceError;
  const fn = ctx.Function.prototype;
  const root = ctx.Object.prototype;
  assert.equal(permitsEval(row,spec.profile),kind !== "abrupt",path);
  for (const k of ["unresolvable","x","iter","result","nextCount","elements"]) {
    assert.equal(k in ctx,false,path);
  }
  return result => {
    assert.equal(result,undefined,path);
    clean();
    expectData(path,ctx,"eval",localEval,true,false,true);
    assert.equal("unresolvable" in ctx,false,path);
    if (kind === "abrupt") probes.throws(error);
    else if (kind === "empty") probes.same(undefined);
    else if (kind === "first") {
      expectData(path,ctx,"x",1,true,true,false);
      trace(row,mode,spec,source,t=>{
        const finish = counters(t,path,["x"],[["set","x",1],["get","x",1]]);
        return output => {
          assert.equal(output,undefined,path);
          finish();
        };
      });
    } else {
      const pair = kind === "spread";
      const steps = pair ? 3 : 1;
      const obj = ctx.iter;
      assert.equal(Object.getPrototypeOf(obj),root,path);
      expectData(path,ctx,"iter",obj,true,true,false);
      expectData(path,obj,Symbol.iterator,obj[Symbol.iterator],true,true,true);
      assert.equal(Object.getPrototypeOf(obj[Symbol.iterator]),fn,path);
      if (kind === "exhausted") {
        probes.same(undefined);
        expectData(path,ctx,"result",undefined,true,true,false);
        assert.equal("x" in ctx,false,path);
      } else {
        assert.ok(["leading","trailing","spread"].includes(kind),path);
        probes.same(pair ? 1 : 0);
        probes.same("global");
        expectData(path,ctx,"x","global",true,true,false);
      }
      if (pair) {
        const xs = ctx.elements;
        assert.equal(Array.isArray(xs),true,path);
        assert.equal(xs.length,2,path);
        assert.equal(xs[0],"x = 1;",path);
        assert.equal(xs[1],"x = 2;",path);
      } else assert.equal("elements" in ctx,false,path);
      probes.same(steps);
      expectData(path,ctx,"nextCount",steps,true,true,false);
      trace(row,mode,spec,source,t=>{
        const finish = iteratorTrace(t,path,kind);
        return output => {
          assert.equal(output,undefined,path);
          finish();
        };
      });
    }
    probes.finish(kind === "first" ? 0 : spec.probes);
  };
}

export const evalArguments = makeObserver(cases,monitor);
