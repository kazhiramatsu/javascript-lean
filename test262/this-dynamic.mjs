import assert from "node:assert/strict";
import { makeObserver, noFailure } from "./try-flow.mjs";
import { expectData } from "./annex-eval-common.mjs";
import { pinned, select } from "./function-checked.mjs";


const cases = new Map([
  ["test/language/function-code/10.4.3-1-13-s.js",{"sha256":"ad8ea82c131026779b0edfecb67d4dc6b4de546dd07642464d9ea8c09f21a409","profile":"thisDynamicStrict","kind":13,"probes":1,"dynamic":true}],
  ["test/language/function-code/10.4.3-1-13gs.js",{"sha256":"763095b80abae27f23e4e9b71a4975d3d3561c77c4e65695f68d3580a8a2c385","profile":"thisDynamicStrict","kind":13,"probes":0,"dynamic":true}],
  ["test/language/function-code/10.4.3-1-14-s.js",{"sha256":"955d97340953d91f318557d4435e2692ba3618b5fa5d739c2866894e9b7b9b92","profile":"thisDynamicSloppy","kind":14,"probes":1,"dynamic":true}],
  ["test/language/function-code/10.4.3-1-14gs.js",{"sha256":"c8bf498835735ec3614a21bef48e5caa384045b9f29ae5cfca6948fdd7662973","profile":"thisDynamicSloppy","kind":14,"probes":0,"dynamic":true}],
  ["test/language/function-code/10.4.3-1-15-s.js",{"sha256":"f156615db8f8543bb7596782fc224282b938f8ad236450867590185bc520eb26","profile":"thisDynamicStrict","kind":15,"probes":1,"dynamic":true}],
  ["test/language/function-code/10.4.3-1-15gs.js",{"sha256":"6b92e7d09c6e430365b1969760f7b9827d5e4f8735604d67cf7079834d2d4503","profile":"thisDynamicStrict","kind":15,"probes":0,"dynamic":true}],
  ["test/language/function-code/10.4.3-1-16-s.js",{"sha256":"638bcd42915f37556dee914426dd99cfde68aeda9551ca8846d3071a59ab25fa","profile":"thisDynamicSloppy","kind":16,"probes":1,"dynamic":true}],
  ["test/language/function-code/10.4.3-1-16gs.js",{"sha256":"52bdcf8773d9b13c35e9d98fb677a53cd0ad85ee6c35cb194d62186800714362","profile":"thisDynamicSloppy","kind":16,"probes":0,"dynamic":true}],
  ["test/language/function-code/10.4.3-1-17-s.js",{"sha256":"71c7eb45026321e56ad90d88e6653809a3f52279d46f46d85cfb2f3cf978dd9e","profile":"thisDynamicStrict","kind":17,"probes":2,"dynamic":true}],
  ["test/language/function-code/10.4.3-1-17gs.js",{"sha256":"e0a22541352ea951fd4b10bf529ef5190a939c309349cdf360e183ff83665cba","profile":"thisDynamicStrict","kind":17,"probes":0,"dynamic":true}],
  ["test/language/function-code/10.4.3-1-18gs.js",{"sha256":"b60ae84c81701a2920d7cde48a70ff9a7c7f468ead065f50a919994b6a18de2d","profile":"thisDynamicSloppy","kind":18,"probes":0,"dynamic":true}],
  ["test/language/function-code/10.4.3-1-19-s.js",{"sha256":"331c0c8fccb6de9e15e6ead3615acb6d80dbf79c3e78c0214b5d407c367174ee","profile":"thisDynamicStrict","kind":19,"probes":1,"dynamic":true}],
  ["test/language/function-code/10.4.3-1-19gs.js",{"sha256":"47824b8ed8921370cd9f7b5057a657dfc1aa370c40ddc6ead00251d7bcf9a1e0","profile":"thisDynamicStrict","kind":19,"probes":0,"dynamic":true}],
  ["test/language/function-code/10.4.3-1-20-s.js",{"sha256":"1df732e7638bffea19eb1b3c2dd7183373a327556809aa0a2b9e6278b1a73a49","profile":"thisDynamicSloppy","kind":20,"probes":1,"dynamic":true}],
  ["test/language/function-code/10.4.3-1-20gs.js",{"sha256":"10abe91534f6c14c90fd4a6ff44770a34ae4270a18c4d2f3d0f5d1a45c2e6555","profile":"thisDynamicSloppy","kind":20,"probes":0,"dynamic":true}],
  ["test/language/function-code/10.4.3-1-63-s.js",{"sha256":"490be3867882612c5119a6874042e08bc3faccc3763ec691b25e064458e6a47d","profile":"thisDynamic","kind":63,"probes":1,"dynamic":true}],
  ["test/language/function-code/10.4.3-1-63gs.js",{"sha256":"e214d79f23bc0efd57aea04194d05983f5df5ef9f102892cae0ca552a3564a08","profile":"thisDynamic","kind":63,"probes":0,"dynamic":true}],
  ["test/language/function-code/10.4.3-1-64-s.js",{"sha256":"392f9a3ff13efea61d8dc33aaf125b0346705bda096fb8959ab3f0679f83bef4","profile":"thisDynamic","kind":64,"probes":1,"dynamic":true}],
  ["test/language/function-code/10.4.3-1-64gs.js",{"sha256":"f0fcaed274a52a871f0231de36d08c2db9d19a46594dc359a6ae40811f724d96","profile":"thisDynamic","kind":64,"probes":0,"dynamic":true}],
  ["test/language/function-code/10.4.3-1-65-s.js",{"sha256":"6d700708e9d44aa70133a7db6a4fa5035f1e0a078ccd335a21ae49a2644c2325","profile":"thisDynamic","kind":65,"probes":1,"dynamic":true}],
  ["test/language/function-code/10.4.3-1-65gs.js",{"sha256":"9158ba0d289c5c1a3f881288383c73905e1c6d10f1084d4401eb0d829c8e3249","profile":"thisDynamic","kind":65,"probes":0,"dynamic":true}],
  ["test/language/function-code/10.4.3-1-82-s.js",{"sha256":"f501dcefb4129650e3125fcfc2047d7fa40a4b99ee0aed12145a175e77bccbd1","profile":"thisDynamicSloppy","kind":82,"probes":1,"dynamic":true}],
  ["test/language/function-code/10.4.3-1-82gs.js",{"sha256":"acbe6aef0fc06f5f0fd1e3742148c330cff7907f14678459b0b829104737ecb3","profile":"thisDynamicSloppy","kind":82,"probes":0,"dynamic":true}],
  ["test/language/function-code/10.4.3-1-83-s.js",{"sha256":"315316076697db1a0c3520d09bd2f99476fd6e2bf99019072b659ede6fc5de59","profile":"thisDynamicSloppy","kind":83,"probes":1,"dynamic":true}],
  ["test/language/function-code/10.4.3-1-83gs.js",{"sha256":"0cf89fe2d284f65e3810d0a66dade3bd5baa9f3b91c542756cc42adce75e876f","profile":"thisDynamicSloppy","kind":83,"probes":0,"dynamic":true}],
  ["test/language/function-code/10.4.3-1-84-s.js",{"sha256":"dcae7d406fde05c4ebafc6ce544c5fa984de1ff4dd9450433d8cbd0097a70d0e","profile":"thisDynamicSloppy","kind":84,"probes":1,"dynamic":true}],
  ["test/language/function-code/10.4.3-1-84gs.js",{"sha256":"2b7d1bb5800f34cd18ee8d401823f8c97f3e108b2fec05d804923517ab682441","profile":"thisDynamicSloppy","kind":84,"probes":0,"dynamic":true}],
]);

const profiles = new Map([
  ["thisDynamic",{flags:[],modes:["sloppy","strict"]}],
  ["thisDynamicStrict",{flags:["onlyStrict"],modes:["strict"]}],
  ["thisDynamicSloppy",{flags:["noStrict"],modes:["sloppy"]}]
]);
export const {verifyEval,permitsEval,requireSource,trace} = pinned(cases,profiles);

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


function calls(ctx,path) {
  const log = [];
  const wrap = (fn,kind) => new Proxy(fn,{
    apply(target,self,args) {
      log.push([kind,...args]);
      const result = Reflect.apply(target,self,args);
      assert.equal(result,undefined,path);
      return result;
    }
  });
  ctx.assert.sameValue = wrap(ctx.assert.sameValue,"same");
  ctx.assert.notSameValue = wrap(ctx.assert.notSameValue,"different");
  ctx.assert = wrap(ctx.assert,"truth");
  return expected => {
    assert.equal(log.length,expected.length,path);
    for (let i=0;i<log.length;i++) {
      assert.equal(log[i].length,expected[i].length,path);
      for (let j=0;j<log[i].length;j++) assert.equal(log[i][j],expected[i][j],path);
    }
  };
}

function expected(spec,root) {
  if (!spec.probes) return [];
  switch (spec.kind) {
    case 13: case 15: return [["different","object","undefined","f()"]];
    case 14: case 16: return [["same","undefined","undefined","f()"]];
    case 17: return [
      ["same","undefined","undefined",'eval("typeof this")'],
      ["different",undefined,root,'eval("this")']
    ];
    case 19: return [["same",root,root,'my_eval("this")']];
    case 20: return [["same",root,root]];
    default: return [["truth",true]];
  }
}

function constructed(n) {
  return n <= 16 || [64,65,83,84].includes(n);
}

// The original Script runs in the unmodified realm first. Instrument
// Function only in a second realm. The intrinsic eval is never wrapped.
function traceConstructor(ctx,path,n) {
  const count = {created:0,called:0};
  const useNew = [15,16,65,84].includes(n);
  const body = n <= 16
    ? ([14,16].includes(n) ? '"use strict";\n' : "") + "return typeof this;"
    : (n >= 83 ? '"use strict";' : "") + "return f();";
  function record(created,args,construct) {
    count.created++;
    assert.equal(construct,useNew,path);
    assert.equal(args.length,1,path);
    assert.equal(args[0],body,path);
    assert.equal(typeof created,"function",path);
    assert.equal(created.name,"anonymous",path);
    assert.equal(created.length,0,path);
    return new Proxy(created,{
      apply(target,self,actuals) {
        count.called++;
        assert.equal(self,undefined,path);
        assert.equal(actuals.length,0,path);
        const result = Reflect.apply(target,self,actuals);
        assert.equal(result,n > 16 ? true : [14,16].includes(n) ? "undefined" : "object",path);
        return result;
      }
    });
  }
  ctx.Function = new Proxy(ctx.Function,{
    apply(target,self,args) {
      return record(Reflect.apply(target,self,args),args,false);
    },
    construct(target,args,newTarget) {
      return record(Reflect.construct(target,args,newTarget),args,true);
    }
  });
  return result => {
    assert.equal(result,undefined,path);
    assert.equal(count.created,1,path);
    assert.equal(count.called,1,path);
  };
}

function monitor(ctx,row,mode,spec,source) {
  const {path} = row, n = spec.kind;
  requireSource(row,spec,source);
  const root = ctx.globalThis, intrinsic = ctx.eval, factory = ctx.Function;
  const fn = factory.prototype, base = ctx.Object.prototype;
  const clean = noFailure(ctx,path), finish = calls(ctx,path);
  const bindings = ["global","my_eval","testcase","f"];
  for (const name of bindings) assert.equal(name in ctx,false,path);
  return result => {
    clean();
    assert.equal(result,undefined,path);
    assert.equal(ctx.eval,intrinsic,path);
    assert.equal(ctx.Function,factory,path);
    const wants = expected(spec,root);
    assert.equal(wants.length,spec.probes,path);
    finish(wants);
    const receiver = n >= 17 && n <= 20;
    const procedure = receiver && spec.probes > 0;
    const visible = !receiver ? ["f"] : procedure ? ["global","testcase"] : n >= 19 ? ["my_eval"] : [];
    for (const name of bindings) assert.equal(Object.hasOwn(ctx,name),visible.includes(name),path);
    if (procedure) {
      expectData(path,ctx,"global",root,true,true,false);
      ordinary(path,ctx,"testcase",fn,base);
    } else if (receiver) {
      if (n >= 19) expectData(path,ctx,"my_eval",intrinsic,true,true,false);
    } else if (n > 16 && (!spec.probes || !constructed(n))) {
      ordinary(path,ctx,"f",fn,base);
    } else {
      const f = ctx.f;
      assert.equal(typeof f,"function",path);
      expectData(path,ctx,"f",f,true,true,n > 16);
      assert.equal(Object.getPrototypeOf(f),fn,path);
      if (n <= 16) expectData(path,f,"name","anonymous",false,false,true);
      expectData(path,f,"length",0,false,false,true);
      expectData(path,f,"prototype",f.prototype,true,false,false);
      assert.equal(Object.getPrototypeOf(f.prototype),base,path);
      expectData(path,f.prototype,"constructor",f,true,false,true);
    }
    if (constructed(n)) trace(row,mode,spec,source,fresh => traceConstructor(fresh,path,n));
  };
}

export const thisDynamic = makeObserver(select(cases,"thisDynamic"),monitor);
export const thisDynamicStrict = makeObserver(select(cases,"thisDynamicStrict"),monitor);
export const thisDynamicSloppy = makeObserver(select(cases,"thisDynamicSloppy"),monitor);
