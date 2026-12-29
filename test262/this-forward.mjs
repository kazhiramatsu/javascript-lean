import assert from "node:assert/strict";
import { makeObserver, noFailure } from "./try-flow.mjs";
import { expectData } from "./annex-eval-common.mjs";
import { literalProbes } from "./literal-probes.mjs";
import { pinned, select } from "./function-checked.mjs";

const cases = new Map([
  ["test/language/function-code/10.4.3-1-62-s.js",{"sha256":"667153e5e32acb7e4067c4d751e258ca18cfc16dc72c790d953263507890ff98","profile":"thisForward","kind":62,"probes":1}],
  ["test/language/function-code/10.4.3-1-62gs.js",{"sha256":"5efebd7d1b620393f993048bf3e6f2791ea0b32e6cefc330e38969981494b4a6","profile":"thisForward","kind":62,"probes":0}],
  ["test/language/function-code/10.4.3-1-66-s.js",{"sha256":"c2c78c53c1d35eae6f43ac5fadeea65c53f810bea06ee2b373e9d06d555b745c","profile":"thisForward","kind":66,"probes":1}],
  ["test/language/function-code/10.4.3-1-66gs.js",{"sha256":"d656ccd1cc8447ab6177fc76cc72dfa5e9495ae503c1647dff38984e13a70636","profile":"thisForward","kind":66,"probes":0}],
  ["test/language/function-code/10.4.3-1-67-s.js",{"sha256":"ffd64ccb1d176340bb69eaf9534c4edbe1e55aca7268f1285937570d66c68727","profile":"thisForward","kind":67,"probes":1}],
  ["test/language/function-code/10.4.3-1-67gs.js",{"sha256":"8bb12a3596c9f03a054499dc8f233dc55556d425debf42ee981b3089e1cef2ef","profile":"thisForward","kind":67,"probes":0}],
  ["test/language/function-code/10.4.3-1-68-s.js",{"sha256":"7a3871631fb5daab73d70109e1c1d872733e3bd23d53e4dfc846a30c08f8837b","profile":"thisForward","kind":68,"probes":1}],
  ["test/language/function-code/10.4.3-1-68gs.js",{"sha256":"b42dd68cc4fcad25be598d11ed16f5d7ce4edcfc378e48ca90901e61817c589c","profile":"thisForward","kind":68,"probes":0}],
  ["test/language/function-code/10.4.3-1-69-s.js",{"sha256":"347df490b41b8151f453ac3e01cf9c4869a2033edf10e7daf08a8a39191a8ec1","profile":"thisForward","kind":69,"probes":1}],
  ["test/language/function-code/10.4.3-1-69gs.js",{"sha256":"f25023e4127392592b3bfa21c2fe18d0d536cb4e3e0ec8f279d987543afdc46a","profile":"thisForward","kind":69,"probes":0}],
  ["test/language/function-code/10.4.3-1-70-s.js",{"sha256":"7445043c736fc0ed82156ba292c76e8ea0e1f830d4ca339b9ec35d62ed980ded","profile":"thisForward","kind":70,"probes":1}],
  ["test/language/function-code/10.4.3-1-70gs.js",{"sha256":"c58bb5013ce2fc12c203e223d3164862d4ad2690664e9687515b1d658bbb9789","profile":"thisForward","kind":70,"probes":0}],
  ["test/language/function-code/10.4.3-1-71-s.js",{"sha256":"d8a00f2e1523ea695f6f769f7506e67ff02f165769cb99bc77543b732e2235bd","profile":"thisForward","kind":71,"probes":1}],
  ["test/language/function-code/10.4.3-1-71gs.js",{"sha256":"9d325fbd7990d37f38d55716cef3263d887ca62718df0b355244a26ce00de071","profile":"thisForward","kind":71,"probes":0}],
  ["test/language/function-code/10.4.3-1-72-s.js",{"sha256":"485d3b180f7aa9fbfefc9db54f04b81abf0a95e2d3b367def27274f8e0ca6787","profile":"thisForward","kind":72,"probes":1}],
  ["test/language/function-code/10.4.3-1-72gs.js",{"sha256":"7cdf94f3c31c177f3090a8461db766e88ba399e808c858dae02a2e20dff850b5","profile":"thisForward","kind":72,"probes":0}],
  ["test/language/function-code/10.4.3-1-73-s.js",{"sha256":"6dd0b6e81f115ef02c023a59c2e490eff86bed0a865d5be4095518b592f18338","profile":"thisForward","kind":73,"probes":1}],
  ["test/language/function-code/10.4.3-1-73gs.js",{"sha256":"1c677acf2cbb3286ad25750836b70a07d786aa100bc46a2fbc17f4eef1ba3781","profile":"thisForward","kind":73,"probes":0}],
  ["test/language/function-code/10.4.3-1-74-s.js",{"sha256":"31486051ab27167185e7b8f79f3ddeb9e2138822128055a50a8a04ca239e335e","profile":"thisForward","kind":74,"probes":1}],
  ["test/language/function-code/10.4.3-1-74gs.js",{"sha256":"bc8019b497b8e3443dec53810a2550222af97abdc7e4ad79646e659d9d96f677","profile":"thisForward","kind":74,"probes":0}],
  ["test/language/function-code/10.4.3-1-75-s.js",{"sha256":"e5d2d3011fa64881608dd1393105d75dd7ce3ab0c4c391af3aa54478fc9687cd","profile":"thisForward","kind":75,"probes":1}],
  ["test/language/function-code/10.4.3-1-75gs.js",{"sha256":"5c502ce8d8a6fc4d5dc766cc2c974266d0cc6606f84f96c1616045a9a2c607f4","profile":"thisForward","kind":75,"probes":0}],
  ["test/language/function-code/10.4.3-1-76-s.js",{"sha256":"80b4ae3148746362804d4db29da863eca82b58fd3412bc2ae133780403076336","profile":"thisForward","kind":76,"probes":1}],
  ["test/language/function-code/10.4.3-1-76gs.js",{"sha256":"154494c39113fe5982d42004fa0c80f6932ed9ed04ee65c63e5bde33c84d08e3","profile":"thisForward","kind":76,"probes":0}],
  ["test/language/function-code/10.4.3-1-77-s.js",{"sha256":"21bb08fc1fb422915597be74a3494ed69d499a98b3bc1aefa58735b1f8ae0236","profile":"thisForward","kind":77,"probes":1}],
  ["test/language/function-code/10.4.3-1-77gs.js",{"sha256":"6b1a080bb5e53b7f6fb777af06065cc769917ad9e27a96c0de550f3d3ea46452","profile":"thisForward","kind":77,"probes":0}],
  ["test/language/function-code/10.4.3-1-78-s.js",{"sha256":"a7f0116518aa72e0c2929d2d7833e100434adc21662375a59876a72daa5e25ff","profile":"thisForward","kind":78,"probes":1}],
  ["test/language/function-code/10.4.3-1-78gs.js",{"sha256":"3adc5732f8df25509d3285b11512fba7ac2eb68989f369b4128fd4f87b0ce663","profile":"thisForward","kind":78,"probes":0}],
  ["test/language/function-code/10.4.3-1-79-s.js",{"sha256":"82d81a94dd211614c6ae2a51b046fe03f357d02ecc4413b7a6d8b5eb605ab3eb","profile":"thisForward","kind":79,"probes":1}],
  ["test/language/function-code/10.4.3-1-79gs.js",{"sha256":"f56179b11a6978400245ead6a6da41b4e22e3ddd55c359402ddaabc99894d739","profile":"thisForward","kind":79,"probes":0}],
  ["test/language/function-code/10.4.3-1-80-s.js",{"sha256":"8f31ed840493c3725b77ba690988f4568ee4e4527aeb924a272c561d815a041e","profile":"thisForwardSloppy","kind":80,"probes":1}],
  ["test/language/function-code/10.4.3-1-80gs.js",{"sha256":"07ff9a216f8b351bb8d4bc8f25b07979b97c57a67b33c5dbf5c1f71b1cee02fe","profile":"thisForwardSloppy","kind":80,"probes":0}],
  ["test/language/function-code/10.4.3-1-81-s.js",{"sha256":"b7c83bb17ea4da0193d2c53ca52c0bfb7ed6d7c0e6e427f19bfe8198fb73c10d","profile":"thisForwardSloppy","kind":81,"probes":1}],
  ["test/language/function-code/10.4.3-1-81gs.js",{"sha256":"5f6fd154c9a14608c4bf4dd8cf99fd962f1212946411dc6f8a897321d03cc023","profile":"thisForwardSloppy","kind":81,"probes":0}],
  ["test/language/function-code/10.4.3-1-85-s.js",{"sha256":"e8cbe727da6d12d897138cbd5fd0acca32d6333e11de5b4f5443f5189a3eae0b","profile":"thisForwardSloppy","kind":85,"probes":1}],
  ["test/language/function-code/10.4.3-1-85gs.js",{"sha256":"b1add182c4d512dfb10a8707c5860c7bdaf76b8f7d22cf012ada7af6acb1dc17","profile":"thisForwardSloppy","kind":85,"probes":0}],
  ["test/language/function-code/10.4.3-1-86-s.js",{"sha256":"230c186952c847a5edea89c0d2d91231fa6fb4559b40bdd8d276a765e04e5570","profile":"thisForwardSloppy","kind":86,"probes":1}],
  ["test/language/function-code/10.4.3-1-86gs.js",{"sha256":"f279e99dcac5c03bb62272e619e3749878813e3a1ed21efd0a95291493f9d822","profile":"thisForwardSloppy","kind":86,"probes":0}],
  ["test/language/function-code/10.4.3-1-87-s.js",{"sha256":"be750bdcf6f3c3852d36d9374eca642b07130af081aa124f77ab84f3ef27e2cf","profile":"thisForwardSloppy","kind":87,"probes":1}],
  ["test/language/function-code/10.4.3-1-87gs.js",{"sha256":"5bb3f8062b02797f39479cddea2d2bc68f9b68be547786214368d9d1d666ed88","profile":"thisForwardSloppy","kind":87,"probes":0}],
  ["test/language/function-code/10.4.3-1-88-s.js",{"sha256":"de2157c9c8238c874160be13e1e2d1fc493c95efcd9feda0df8e9a29a06ab764","profile":"thisForwardSloppy","kind":88,"probes":1}],
  ["test/language/function-code/10.4.3-1-88gs.js",{"sha256":"9bc62418bf4ca72ec505adaa796855c903ee9611bef1dc74c52282ec66e8b1a0","profile":"thisForwardSloppy","kind":88,"probes":0}],
  ["test/language/function-code/10.4.3-1-89-s.js",{"sha256":"da807ea73fc16ec6bd16ec6e05bfc821646c87356e5a00a38e93bef11ab56a46","profile":"thisForwardSloppy","kind":89,"probes":1}],
  ["test/language/function-code/10.4.3-1-89gs.js",{"sha256":"0779b0f18654d8db30c9d722c4b7858484241207f0af8469b32fd67f2d522003","profile":"thisForwardSloppy","kind":89,"probes":0}],
  ["test/language/function-code/10.4.3-1-90-s.js",{"sha256":"81cf61f255beb04bfe9cdb17cfa227b14da0a16d29f26ee88b40181f50d7f98d","profile":"thisForwardSloppy","kind":90,"probes":1}],
  ["test/language/function-code/10.4.3-1-90gs.js",{"sha256":"b3f3041297deb7b1a5eb45bc164f6bea511b559cd2997d638fe71ed9408b8d70","profile":"thisForwardSloppy","kind":90,"probes":0}],
  ["test/language/function-code/10.4.3-1-91-s.js",{"sha256":"7d7aae741b48a683aa991512c0b1917ba34553689918107e40c55cab3164f0ef","profile":"thisForwardSloppy","kind":91,"probes":1}],
  ["test/language/function-code/10.4.3-1-91gs.js",{"sha256":"17294277ee988c84e388351ef6cd3ceaa5c73b8d26a4170063fe1fc12a2f7791","profile":"thisForwardSloppy","kind":91,"probes":0}],
  ["test/language/function-code/10.4.3-1-92-s.js",{"sha256":"08c3ef4ef539e43acb025e20ad0b7c60c31cccdae7be2beceac9da05b592e071","profile":"thisForwardSloppy","kind":92,"probes":1}],
  ["test/language/function-code/10.4.3-1-92gs.js",{"sha256":"adcff1cba29d50df291f1d4a342dddea9695b85d9ac241082b495e5247aa6b0a","profile":"thisForwardSloppy","kind":92,"probes":0}],
  ["test/language/function-code/10.4.3-1-93-s.js",{"sha256":"aa13721047e0ed4f15d6ed5c8f3ceb256d52f742d600b85ecb50c116c44e90f1","profile":"thisForwardSloppy","kind":93,"probes":1}],
  ["test/language/function-code/10.4.3-1-93gs.js",{"sha256":"5e82a929adb078a21b2f3ae1cd3c14fd4de0ade9273a5797454bc45fa1db5354","profile":"thisForwardSloppy","kind":93,"probes":0}],
  ["test/language/function-code/10.4.3-1-94-s.js",{"sha256":"4871b73ad9027f2f98b66fb9974e82638d39e3d2cf08ef8618ed08b1391ed3d7","profile":"thisForwardSloppy","kind":94,"probes":1}],
  ["test/language/function-code/10.4.3-1-94gs.js",{"sha256":"73801ef9e744bb2e3d2c7dd115c81b8ed5507993059c81ccdb943b2a1b557dfb","profile":"thisForwardSloppy","kind":94,"probes":0}],
  ["test/language/function-code/10.4.3-1-95-s.js",{"sha256":"f7d099e1e880fdef3c66847da2c6178659e49030c5e02c7e8c4f50c21d518800","profile":"thisForwardSloppy","kind":95,"probes":1}],
  ["test/language/function-code/10.4.3-1-95gs.js",{"sha256":"30662ada9446fea3a86a9e20e7a9a9610c39132fe97598e03daa7d728328e7ca","profile":"thisForwardSloppy","kind":95,"probes":0}],
  ["test/language/function-code/10.4.3-1-96-s.js",{"sha256":"156f9d920023f5254dacad030a1fe3d9b3d9efcbc9766dabd25436cf25ff8686","profile":"thisForwardSloppy","kind":96,"probes":1}],
  ["test/language/function-code/10.4.3-1-96gs.js",{"sha256":"91e932e73aea2f79441a635b5f3ebdf0709116700debd9f7a6e8b0b712d1978d","profile":"thisForwardSloppy","kind":96,"probes":0}],
  ["test/language/function-code/10.4.3-1-97-s.js",{"sha256":"9312b6a46e6d2bf628928678dbdfc8633d22fd88948b72604300cd57c287cfcf","profile":"thisForwardSloppy","kind":97,"probes":1}],
  ["test/language/function-code/10.4.3-1-97gs.js",{"sha256":"cd75df0f0ff0fe353a859e73b89e0c55a0397e9df78e0a22459a0534c3a86fbd","profile":"thisForwardSloppy","kind":97,"probes":0}],
  ["test/language/function-code/10.4.3-1-98-s.js",{"sha256":"3a3dc698aa21c179567d761a40e735936283f71b057d0373d0f838e3dba9faf6","profile":"thisForwardSloppy","kind":98,"probes":1}],
  ["test/language/function-code/10.4.3-1-98gs.js",{"sha256":"6507ec3ff5d780bd6494055f09c5ac4fbf20fc5bb1bd102600c5c71fc6809ec3","profile":"thisForwardSloppy","kind":98,"probes":0}],
  ["test/language/function-code/10.4.3-1-99-s.js",{"sha256":"6652afecfd13030fe29e9bacba511e033b234f6ff986f4d696dd3d7bf5b6c120","profile":"thisForwardSloppy","kind":99,"probes":1}],
  ["test/language/function-code/10.4.3-1-99gs.js",{"sha256":"6da999551e6eebf6d2cb199fef9945df4c5a649f04c9881d086f1fd723085e8a","profile":"thisForwardSloppy","kind":99,"probes":0}],
]);

const profiles = new Map([
  ["thisForward",{flags:[],modes:["sloppy","strict"]}],
  ["thisForwardSloppy",{flags:["noStrict"],modes:["sloppy"]}]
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

function layout(n) {
  if (n === 62 || n === 81) return {method:null};
  const k = n <= 80 ? n-66 : n-85;
  const method = ["apply","call","bind"][Math.floor(k/5)];
  const arg = ["","null","undefined","o",n <= 80 ? "this" : "global"][k%5];
  const expression = "f."+method+"("+arg+")"+(method === "bind" ? "()" : "");
  return {method,arg,expression};
}

function assertions(row,spec,probes,root) {
  const n = spec.kind;
  if (spec.probes) {
    const {arg,expression} = layout(n);
    if (n === 62) probes.same(undefined,"foo()");
    else if (n === 81) probes.truth("foo() !== true");
    else if (n === 89) probes.same(root);
    else if (n > 81) probes.truth();
    else if (arg === "this") probes.same(root,expression);
    else probes.truth(expression+" !== true");
  }
  probes.finish(spec.probes);
}

// A disposable second realm checks the incoming thisArg before any
// ordinary function binding and the value returned by the exact target.
// It preserves the unmodified intrinsics in the first observation.
function forward(ctx,row,spec) {
  const {path} = row;
  const n = spec.kind;
  const {method,arg} = layout(n);
  const fn = ctx.Function.prototype;
  const root = ctx.globalThis;
  const saved = fn[method];
  let sent = 0, returned = 0;
  function receive(value) {
    assert.equal(returned++,0,path);
    assert.equal(value,n === 89 || arg === "this" ? root : true,path);
    return value;
  }
  fn[method] = new Proxy(saved,{
    apply(target,self,args) {
      if (self !== ctx.f) return Reflect.apply(target,self,args);
      assert.equal(sent++,0,path);
      assert.equal(args.length,arg === "" ? 0 : 1,path);
      const x = arg === "o" ? ctx.o : arg === "null" ? null :
        arg === "this" || arg === "global" ? root : undefined;
      assert.equal(args[0],x,path);
      const result = Reflect.apply(target,self,args);
      if (method !== "bind") return receive(result);
      assert.equal(typeof result,"function",path);
      assert.equal(result.length,0,path);
      assert.equal(result.name,"bound f",path);
      return new Proxy(result,{
        apply(bound,receiver,actual) {
          assert.equal(receiver,undefined,path);
          assert.equal(actual.length,0,path);
          return receive(Reflect.apply(bound,receiver,actual));
        }
      });
    }
  });
  return output => {
    assert.equal(output,undefined,path);
    assert.equal(sent,1,path);
    assert.equal(returned,1,path);
  };
}

function monitor(ctx,row,mode,spec,source) {
  const {path} = row, n = spec.kind;
  requireSource(row,spec,source);
  const names = ["f","foo","o","global"];
  for (const name of names) assert.equal(name in ctx,false,path);
  const fn = ctx.Function.prototype, object = ctx.Object.prototype, root = ctx.globalThis;
  const intact = [fn.call,fn.apply,fn.bind];
  const clean = noFailure(ctx,path);
  const probes = literalProbes(ctx,path);
  return output => {
    assert.equal(output,undefined,path);
    clean();
    assertions(row,spec,probes,root);
    ordinary(path,ctx,"f",fn,object);
    assert.equal(fn.call,intact[0],path);
    assert.equal(fn.apply,intact[1],path);
    assert.equal(fn.bind,intact[2],path);
    const {method,arg} = layout(n);
    if (method === null) ordinary(path,ctx,"foo",fn,object);
    else assert.equal("foo" in ctx,false,path);
    if (arg === "o") {
      expectData(path,ctx,"o",ctx.o,true,true,false);
      assert.equal(Object.getPrototypeOf(ctx.o),object,path);
      assert.equal(Reflect.ownKeys(ctx.o).length,0,path);
      assert.notEqual(ctx.o,root,path);
    } else assert.equal("o" in ctx,false,path);
    if (n >= 86 && arg !== "o") expectData(path,ctx,"global",root,true,true,false);
    else assert.equal("global" in ctx,false,path);
    if (method) trace(row,mode,spec,source,fresh => forward(fresh,row,spec));
  };
}

export const thisForward = makeObserver(select(cases,"thisForward"),monitor);
export const thisForwardSloppy = makeObserver(select(cases,"thisForwardSloppy"),monitor);
