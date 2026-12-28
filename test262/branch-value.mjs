import assert from "node:assert/strict";
import { bindings, makeObserver, noFailure, instrument } from "./try-flow.mjs";

const cases = new Map([
  ["test/language/expressions/conditional/S11.12_A2.1_T1.js",{"sha256":"2a89818301759d79eb6742d36697478ced682e488d8271ee64a5e8887c13e590","kind":"booleans","checks":6}],
  ["test/language/expressions/conditional/S11.12_A2.1_T2.js",{"sha256":"9e47cf9637666ab7fcc9e0d51abb50cb74a07cb362aa77e55cdaf74bfb3b2f31","kind":"missingTest","checks":1}],
  ["test/language/expressions/conditional/S11.12_A2.1_T3.js",{"sha256":"0b0d5870e2c209ed985062a20655eee0effa65a24dccae78220cc285c964dc9d","kind":"missingYes","checks":1}],
  ["test/language/expressions/conditional/S11.12_A2.1_T4.js",{"sha256":"50e69af74a9f1829bae9250ca28f0465de0647a29ee3a87b0112ff50797e7742","kind":"missingNo","checks":1}],
  ["test/language/expressions/conditional/S11.12_A2.1_T5.js",{"sha256":"bed1cc59e84b0bb934b036b1f541dde0ec2d2d9350d03394dba4acbf1c4f83f0","kind":"yes","checks":1}],
  ["test/language/expressions/conditional/S11.12_A2.1_T6.js",{"sha256":"eb1bdf6031f6e00185305f375f3db09f82fb2eac70dc6fbeb2782298119654ea","kind":"no","checks":1}],
  ["test/language/expressions/conditional/S11.12_A3_T1.js",{"sha256":"a1a16b7ae5e1d7b1220f4808c52b998d5a1b341474b15a30659d7cab4cd004fd","kind":"falseTest","checks":2}],
  ["test/language/expressions/conditional/S11.12_A3_T2.js",{"sha256":"a7cd7c9c0ee392dc24644c4b0803671147b48dc818d8ba58ecfc4c8bc5e58780","kind":"zeroTest","checks":2}],
  ["test/language/expressions/conditional/S11.12_A3_T3.js",{"sha256":"995b28784a9519b9bf8a6e16239ee3d2c5679a64d2e76b6c2fc57128c1d2a53f","kind":"emptyTest","checks":2}],
  ["test/language/expressions/conditional/S11.12_A3_T4.js",{"sha256":"cdf1a36a5a7940fadd7463b1dd67da9222cea57a46c5540db6a71bd1c996efac","kind":"falsePrimitive","checks":2}],
  ["test/language/expressions/conditional/S11.12_A4_T1.js",{"sha256":"9e090fe9b4a1fac700d688b0fe85732330bf6650ade1e98c8b4521a95c95fccf","kind":"trueTest","checks":3}],
  ["test/language/expressions/conditional/S11.12_A4_T2.js",{"sha256":"4dd3a2e3f1edc9889350fb3b91c92f823a269b819eed17e5d1db41d8741d5276","kind":"oneTest","checks":3}],
  ["test/language/expressions/conditional/S11.12_A4_T3.js",{"sha256":"5bc23597fdd0ec9d0d4a292183571c118d8fbc48fff7a9b54645fb96474e7aa2","kind":"textTest","checks":3}],
  ["test/language/expressions/conditional/S11.12_A4_T4.js",{"sha256":"e3998e13802de33af4ddf2b13f0973288ff189c44764a2d79de2b7c7eb6d6883","kind":"truePrimitive","checks":2}],
]);


// Use a second ordinary context for extra counts. The primary run keeps
// all constructors and @@hasInstance unmodified.
function counts(row,mode,spec,source) {
  const {kind} = spec;
  const {path} = row;
  const missing = kind.startsWith("missing");
  const schedule = {
    booleans: ["Boolean",[true,false,true,true,false,true,false,true]],
    yes: ["Object",[undefined]], no: ["Object",[undefined]],
    falseTest: ["Boolean",[true]], zeroTest: ["Number",[1]], emptyTest: ["String",["1"]],
    trueTest: ["Boolean",[true,false]], oneTest: ["Number",[1,NaN]], textTest: ["String",["1","y"]]
  }[kind];
  if (!schedule && !missing) return;
  instrument(row,mode,spec,source,ctx => {
    let n = 0;
    const allocated = new Set();
    if (missing) {
      const ctor = ctx.ReferenceError;
      const key = ctx.Symbol.hasInstance;
      const builtin = ctx.Function.prototype[key];
      Object.defineProperty(ctor,key,{value:function(e) {
        n++;
        assert.equal(this,ctor,path);
        assert.equal(Object.getPrototypeOf(e),ctor.prototype,path);
        const answer = Reflect.apply(builtin,this,[e]);
        assert.equal(answer,true,path);
        return answer;
      }});
    } else {
      const [name,inputs] = schedule;
      ctx[name] = new Proxy(ctx[name],{
        construct(fn,args) {
          assert.ok(n < inputs.length,path);
          assert.equal(args.length,name === "Object" ? 0 : 1,path);
          assert.equal(args[0],inputs[n++],path);
          const v = Reflect.construct(fn,args,fn);
          assert.equal(Object.getPrototypeOf(v),fn.prototype,path);
          assert.equal(allocated.has(v),false,path);
          allocated.add(v);
          return v;
        }
      });
    }
    return output => {
      assert.equal(output,undefined,path);
      assert.equal(n,missing ? 1 : schedule[1].length,path);
      assert.equal(allocated.size,missing ? 0 : n,path);
    };
  });
}

function monitor(ctx,row,mode,spec,source) {
  const {kind} = spec;
  const {path} = row;
  const all = ["x","y","z","e"];
  for (const x of all) assert.equal(x in ctx,false,path);
  const clean = noFailure(ctx,path);
  const prototypes = new Map();
  for (const k of ["Object","Boolean","String","Number"]) {
    prototypes.set(k,[ctx[k].prototype,ctx[k].prototype.valueOf]);
  }
  return result => {
    assert.equal(result,undefined,path);
    clean();
    const seen = new Map();
    function box(name,ctor,payload) {
      const [proto,valueOf] = prototypes.get(ctor);
      const value = ctx[name];
      assert.equal(typeof value,"object",path);
      assert.equal(Object.getPrototypeOf(value),proto,path);
      assert.equal(Reflect.apply(valueOf,value,[]),ctor === "Object" ? value : payload,path);
      seen.set(name,value);
    }
    switch (kind) {
      case "booleans":
        seen.set("x",false);
        box("y","Boolean",false);
        box("z","Boolean",true);
        assert.notEqual(ctx.y,ctx.z,path);
        break;
      case "yes": box("y","Object"); break;
      case "no": box("z","Object"); break;
      case "falseTest": box("z","Boolean",true); break;
      case "zeroTest": box("z","Number",1); break;
      case "emptyTest": box("z","String","1"); break;
      case "trueTest": box("y","Boolean",false); break;
      case "oneTest": box("y","Number",NaN); break;
      case "textTest": box("y","String","y"); break;
      case "falsePrimitive": case "truePrimitive":
      case "missingTest": case "missingYes": case "missingNo": break;
      default: assert.fail(path);
    }
    bindings(ctx,path,all,seen);
    counts(row,mode,spec,source);
  };
}

export const branchValue = makeObserver(cases,monitor);
