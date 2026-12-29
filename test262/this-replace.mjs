import assert from "node:assert/strict";
import { makeObserver, noFailure } from "./try-flow.mjs";
import { expectData } from "./annex-eval-common.mjs";
import { literalProbes } from "./literal-probes.mjs";
import { pinned, select } from "./function-checked.mjs";


const cases = new Map([
  ["test/language/function-code/10.4.3-1-100-s.js",{"sha256":"56e1be0a9d7ebf2bd595641fcdae3411dd421b2b4e4df58b1f93f07a947fd164","profile":"thisReplace","kind":100,"probes":2}],
  ["test/language/function-code/10.4.3-1-100gs.js",{"sha256":"2abaa83d9fc337df242d316f0dd9d43d35f51a97e1e9760f4fedba339a1d2f6c","profile":"thisReplace","kind":100,"probes":0}],
  ["test/language/function-code/10.4.3-1-101-s.js",{"sha256":"3eddf575a5e3fba64edac96f8f99fb0739fd98e4c1d49a14a6e4b8adc5ba5268","profile":"thisReplaceSloppy","kind":101,"probes":2}],
  ["test/language/function-code/10.4.3-1-101gs.js",{"sha256":"3bbcabd573b2854a29459db493743dc9da699d4f9f2c5e69d1f59d2fa7c093a2","profile":"thisReplaceSloppy","kind":101,"probes":0}],
  ["test/language/function-code/10.4.3-1-102-s.js",{"sha256":"2dd74246142bd9c344f0a3c8c9afe8b31c84f1b8bb51572f2fba60b8772db0ad","profile":"thisReplace","kind":102,"probes":2}],
  ["test/language/function-code/10.4.3-1-102gs.js",{"sha256":"e3677eaf05ac695ab213c5a5acb1d84f82800c7c5c7d809d8cdbd4b0031138ad","profile":"thisReplace","kind":102,"probes":0}],
]);

const profiles = new Map([
  ["thisReplace",{flags:[],modes:["sloppy","strict"]}],
  ["thisReplaceSloppy",{flags:["noStrict"],modes:["sloppy"]}]
]);
export const {verifyEval,requireSource,trace} = pinned(cases,profiles);

function ordinary(path,ctx,name,fnProto,objectProto) {
  const f = ctx[name];
  assert.equal(typeof f,"function",path);
  expectData(path,ctx,name,f,true,true,false);
  assert.equal(Object.getPrototypeOf(f),fnProto,path);
  expectData(path,f,"name",name,false,false,true);
  expectData(path,f,"length",0,false,false,true);
  expectData(path,f,"prototype",f.prototype,true,false,false);
  assert.equal(Object.getPrototypeOf(f.prototype),objectProto,path);
  expectData(path,f.prototype,"constructor",f,true,false,true);
}


function extra(ctx,path,n) {
  const expected = n === 101 ? ctx.globalThis : undefined;
  const base = ctx.String.prototype;
  const fnProto = ctx.Function.prototype;
  const order = [];
  base.replace = new Proxy(base.replace,{
    apply(method,subject,args) {
      order.push("method");
      assert.equal(subject,"ab",path);
      assert.equal(args.length,2,path);
      assert.equal(args[0],"b",path);
      const original = args[1];
      assert.equal(typeof original,"function",path);
      assert.equal(Object.getPrototypeOf(original),fnProto,path);
      assert.equal(original.length,0,path);
      if (n !== 102) assert.equal(original,ctx.f,path);
      expectData(path,ctx,"x",3,true,true,false);
      args[1] = new Proxy(original,{
        apply(callback,provided,actuals) {
          order.push("callback");
          assert.equal(provided,undefined,path);
          assert.equal(actuals.length,3,path);
          assert.equal(actuals[0],"b",path);
          assert.equal(actuals[1],1,path);
          assert.equal(actuals[2],"ab",path);
          expectData(path,ctx,"x",3,true,true,false);
          const result = Reflect.apply(callback,provided,actuals);
          assert.equal(result,"a",path);
          expectData(path,ctx,"x",expected,true,true,false);
          order.push("write");
          return result;
        }
      });
      const result = Reflect.apply(method,subject,args);
      assert.equal(result,"aa",path);
      order.push("returned");
      return result;
    }
  });
  return result => {
    assert.equal(result,undefined,path);
    assert.deepEqual(order,["method","callback","write","returned"],path);
    expectData(path,ctx,"x",expected,true,true,false);
  };
}

function monitor(ctx,row,mode,spec,source) {
  const {path} = row, n = spec.kind;
  requireSource(row,spec,source);
  const expected = n === 101 ? ctx.globalThis : undefined;
  const fn = ctx.Function.prototype, base = ctx.Object.prototype;
  const strings = ctx.String.prototype, original = strings.replace;
  const clean = noFailure(ctx,path);
  const probes = literalProbes(ctx,path);
  assert.equal("x" in ctx,false,path);
  assert.equal("f" in ctx,false,path);
  return result => {
    clean();
    assert.equal(result,undefined,path);
    assert.equal(strings.replace,original,path);
    expectData(path,ctx,"x",expected,true,true,false);
    if (n === 102) assert.equal("f" in ctx,false,path);
    else ordinary(path,ctx,"f",fn,base);
    if (spec.probes) {
      if (n === 100) probes.same("aa",'"ab".replace("b", f)');
      else probes.same("aa");
      probes.same(expected,"x");
    }
    probes.finish(spec.probes);
    trace(row,mode,spec,source,fresh => extra(fresh,path,n));
  };
}

export const thisReplace = makeObserver(select(cases,"thisReplace"),monitor);
export const thisReplaceSloppy = makeObserver(select(cases,"thisReplaceSloppy"),monitor);
