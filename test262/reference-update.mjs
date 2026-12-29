import assert from "node:assert/strict";
import { makeObserver, noFailure } from "./try-flow.mjs";
import { pinned } from "./function-checked.mjs";
import { expectData } from "./annex-eval-common.mjs";
import { literalProbes } from "./literal-probes.mjs";

const cases = new Map([
  ["test/language/types/reference/S8.7.2_A2.js",{"sha256":"9ae5619db6cddcb754a8676a2d23e996baeead94bd502392c166eafce9233afb","profile":"referenceUpdate","kind":"variable","probes":0}],
  ["test/language/types/reference/S8.7.2_A3.js",{"sha256":"bc56541a1a82eb14ddafab4423ae9e9d067eb9d1a940ae20feabcc83cddf2a3e","profile":"referenceUpdate","kind":"global","probes":0}],
  ["test/language/types/object/S8.6_A2_T1.js",{"sha256":"04225088b3369f4e4bd1fcf6fc9175e8b33ef1b192d4f8ad80af5215c6612704","profile":"referenceUpdate","kind":"postString","probes":1}],
  ["test/language/types/object/S8.6_A2_T2.js",{"sha256":"08a71899690ea7cc3f427df505bbb22382aaa83d9a5a9aff122d2fee3bf03dd0","profile":"referenceUpdate","kind":"postMissing","probes":1}],
  ["test/language/types/object/S8.6_A3_T1.js",{"sha256":"68567f85f49178d1ed3d8fa3f54e0966f6881a2741447ab506d31cd011ace43a","profile":"referenceUpdate","kind":"preString","probes":1}],
  ["test/language/types/object/S8.6_A3_T2.js",{"sha256":"7eb3e71bd2fe1c0ca55aaea3c5e5b0787abca1c7066a7c21cf400484a7afea57","profile":"referenceUpdate","kind":"preMissing","probes":1}],
  ["test/language/expressions/typeof/get-value.js",{"sha256":"adb1e90f0b1c62813fc0775d8484e2db7ebcbea2d716b035927a2fdf3bbaeaad","profile":"referenceUpdate","kind":"read","probes":3}],
]);

const profiles = new Map([["referenceUpdate",{flags:[],modes:["sloppy","strict"]}]]);
export const {verifyEval, requireSource, trace} = pinned(cases,profiles);

function checkGetter(ctx,path,record) {
  const O = ctx.Object;
  const define = O.defineProperties;
  const proto = ctx.Function.prototype;
  const calls = [];
  let installed;
  let definitions = 0;
  if (record) {
    O.defineProperties = new Proxy(define,{
      apply(fn,receiver,args) {
        assert.equal(definitions++,0,path);
        assert.equal(receiver,O,path);
        assert.equal(args.length,2,path);
        assert.equal(args[0],ctx,path);
        expectData(path,ctx,"count",0,true,true,false);
        const bag = args[1];
        assert.equal(Reflect.ownKeys(bag).length,2,path);
        assert.equal(bag.x.value,1,path);
        assert.equal(Object.getPrototypeOf(bag.y.get),proto,path);
        installed = new Proxy(bag.y.get,{
          apply(g,self,params) {
            const before = ctx.count;
            const result = Reflect.apply(g,self,params);
            calls.push({self,n:params.length,before,after:ctx.count,result});
            return result;
          }
        });
        bag.y.get = installed;
        return Reflect.apply(fn,receiver,args);
      }
    });
  }
  return () => {
    expectData(path,ctx,"x",1,false,false,false);
    expectData(path,ctx,"count",1,true,true,false);
    const d = Object.getOwnPropertyDescriptor(ctx,"y");
    assert.equal(d.enumerable,false,path);
    assert.equal(d.configurable,false,path);
    assert.equal(d.set,undefined,path);
    const g = d.get;
    assert.equal(typeof g,"function",path);
    assert.equal(Object.getPrototypeOf(g),proto,path);
    assert.equal(g.name,"get",path);
    assert.equal(g.length,0,path);
    if (record) {
      assert.equal(definitions,1,path);
      assert.equal(g,installed,path);
      assert.equal(calls.length,1,path);
      const {self,n,before,after,result} = calls[0];
      assert.equal(self,ctx,path);
      assert.equal(n,0,path);
      assert.equal(before,0,path);
      assert.equal(after,1,path);
      assert.equal(result,1,path);
    }
  };
}

function install(ctx,path,spec,record) {
  for (const k of ["x","y","count","__map"]) assert.equal(Reflect.has(ctx,k),false,path);
  const proto = ctx.Object.prototype;
  const done = noFailure(ctx,path);
  const probes = literalProbes(ctx,path);
  const verifyGetter = spec.kind === "read" && checkGetter(ctx,path,record);
  return result => {
    assert.equal(result,undefined,path);
    done();
    if (verifyGetter) {
      probes.same("number",'typeof x === "number"');
      probes.same("number",'typeof y === "number"');
      probes.same(1);
      verifyGetter();
    } else if (spec.kind === "variable" || spec.kind === "global") {
      expectData(path,ctx,"x",NaN,true,true,spec.kind === "global");
    } else {
      const obj = ctx.__map;
      expectData(path,ctx,"__map",obj,true,true,false);
      assert.equal(Object.getPrototypeOf(obj),proto,path);
      assert.equal(Reflect.ownKeys(obj).length,1,path);
      expectData(path,obj,"foo",NaN,true,true,true);
      if (spec.kind === "preMissing") probes.same(NaN,"++__map.foo");
      else probes.same(NaN);
    }
    probes.finish(spec.probes);
  };
}

function monitor(ctx,row,mode,spec,source) {
  requireSource(row,spec,source);
  const finish = install(ctx,row.path,spec,false);
  return result => {
    finish(result);
    if (spec.kind === "read") {
      trace(row,mode,spec,source,t => install(t,row.path,spec,true));
    }
  };
}

export const referenceUpdate = makeObserver(cases,monitor);
