import { Script } from "node:vm";
import assert from "node:assert/strict";
import { makeObserver } from "./try-flow.mjs";
import { literalProbes } from "./literal-probes.mjs";
import { pinned } from "./function-checked.mjs";

const cases = new Map([
  ["test/built-ins/ArrayBuffer/prototype/slice/context-is-not-arraybuffer-object.js",{"sha256":"0bf4121c0633f69d29f845a25779ad777007c7283c05608246e70d82309bb8de","profile":"bufferSlice","kind":"context-is-not-arraybuffer-object","shared":false,"probes":2}],
  ["test/built-ins/ArrayBuffer/prototype/slice/context-is-not-object.js",{"sha256":"9af64f385dd5b4a2b8319e9b9f6645fa070be454e2f7a8725ad42b267af7f62d","profile":"bufferSlice","kind":"context-is-not-object","shared":false,"probes":6}],
  ["test/built-ins/ArrayBuffer/prototype/slice/end-default-if-absent.js",{"sha256":"0d95c0d4fb1a944e9b76983084a94c874212bfa065b0ccfa80b9754af059c950","profile":"bufferSlice","kind":"end-default-if-absent","shared":false,"probes":1}],
  ["test/built-ins/ArrayBuffer/prototype/slice/end-default-if-undefined.js",{"sha256":"d4c8eb21d977649fb95da6320f20f3ad9658145b897f6b93d752d8439f664e91","profile":"bufferSlice","kind":"end-default-if-undefined","shared":false,"probes":1}],
  ["test/built-ins/ArrayBuffer/prototype/slice/end-exceeds-length.js",{"sha256":"60ca08799214391ebe8f049daa9c94dd8ca4d6151e8036debcb2c6635db48c28","profile":"bufferSlice","kind":"end-exceeds-length","shared":false,"probes":3}],
  ["test/built-ins/ArrayBuffer/prototype/slice/extensible.js",{"sha256":"aec5e609be94ba317cbe6c2e9743b78d06db1b3c40940e310b521455f9dec0e3","profile":"bufferSlice","kind":"extensible","shared":false,"probes":1}],
  ["test/built-ins/ArrayBuffer/prototype/slice/negative-end.js",{"sha256":"999216437d2255a51e7e0f632717d1fcda15942cd1fad500ed0f23a956873468","profile":"bufferSlice","kind":"negative-end","shared":false,"probes":3}],
  ["test/built-ins/ArrayBuffer/prototype/slice/negative-start.js",{"sha256":"326f2b9b1a548ad4c73c3d7bfc15b38cab80544df4839f9baa7b10bc0f9a0820","profile":"bufferSlice","kind":"negative-start","shared":false,"probes":3}],
  ["test/built-ins/ArrayBuffer/prototype/slice/number-conversion.js",{"sha256":"9aa473049e0a09eaef133a7cc5dacf1d5fcc2a85c6818872f0bd5f0a1529f630","profile":"bufferSlice","kind":"number-conversion","shared":false,"probes":1}],
  ["test/built-ins/ArrayBuffer/prototype/slice/start-default-if-absent.js",{"sha256":"0448f937dd925ce854d06a572daaa02b7653cb7d75befd8dd0945ef24b848cdd","profile":"bufferSlice","kind":"start-default-if-absent","shared":false,"probes":1}],
  ["test/built-ins/ArrayBuffer/prototype/slice/start-default-if-undefined.js",{"sha256":"842e4d36d7874e5ca57cd9b6d9f9ab079151be18fa599434574a1eff772cc69a","profile":"bufferSlice","kind":"start-default-if-undefined","shared":false,"probes":1}],
  ["test/built-ins/ArrayBuffer/prototype/slice/start-exceeds-end.js",{"sha256":"447f403018447a068bb7084e312fea925c5287e199de37b5fd29cabc98f3a9f5","profile":"bufferSlice","kind":"start-exceeds-end","shared":false,"probes":1}],
  ["test/built-ins/ArrayBuffer/prototype/slice/start-exceeds-length.js",{"sha256":"d11616efc64ad29bfbe12531d923cc448d88990e5f47e28cf602896aaaa025bb","profile":"bufferSlice","kind":"start-exceeds-length","shared":false,"probes":3}],
  ["test/built-ins/ArrayBuffer/prototype/slice/this-is-sharedarraybuffer.js",{"sha256":"a732c76b3c89d080ea90e384c6ccedfd44b47204f19f05224516791903e9dab4","profile":"bufferSlice","kind":"this-is-sharedarraybuffer","shared":false,"probes":1}],
  ["test/built-ins/ArrayBuffer/prototype/slice/tointeger-conversion-end.js",{"sha256":"569d86f6cf2327bb60ee73e9cd732a3345c75d265988921915d74890d4ac7749","profile":"bufferSlice","kind":"tointeger-conversion-end","shared":false,"probes":2}],
  ["test/built-ins/ArrayBuffer/prototype/slice/tointeger-conversion-start.js",{"sha256":"76e63c121b9ed3faf90b78688ece83831a14ee693e60e9bbdd6bd4bff5bf5fe9","profile":"bufferSlice","kind":"tointeger-conversion-start","shared":false,"probes":2}],
  ["test/built-ins/ArrayBuffer/prototype/slice/zero-length-buffer.js",{"sha256":"7ea247d8aa0b2232615b3245991dd27f02850ae808e3e1c09c400ece34dc089c","profile":"bufferSlice","kind":"zero-length-buffer","shared":false,"probes":4}],
  ["test/built-ins/SharedArrayBuffer/prototype/slice/context-is-not-arraybuffer-object.js",{"sha256":"d8a9d8be4b0b328892540b24d16e0077f1b48e29d9feae2ae3574d80a7915a60","profile":"bufferSlice","kind":"context-is-not-arraybuffer-object","shared":true,"probes":2}],
  ["test/built-ins/SharedArrayBuffer/prototype/slice/context-is-not-object.js",{"sha256":"440991a404fa6ed4d5245b9f2fe9060a067ee10434cd8d9ce1f576427583f0f3","profile":"bufferSlice","kind":"context-is-not-object","shared":true,"probes":6}],
  ["test/built-ins/SharedArrayBuffer/prototype/slice/end-default-if-absent.js",{"sha256":"454785fd50c914112407327f38ef47be33b157e64e72cf8a79f21229cd2a3dd6","profile":"bufferSlice","kind":"end-default-if-absent","shared":true,"probes":1}],
  ["test/built-ins/SharedArrayBuffer/prototype/slice/end-default-if-undefined.js",{"sha256":"b1422d48bd43d6b7209c4fd60b6e4f6605c057c0288b6c04f81ab5cb2d4fed44","profile":"bufferSlice","kind":"end-default-if-undefined","shared":true,"probes":1}],
  ["test/built-ins/SharedArrayBuffer/prototype/slice/end-exceeds-length.js",{"sha256":"96c898f0ea5ebcad97faec969984a0e3289a8e8e21f1b97847ae02706decf994","profile":"bufferSlice","kind":"end-exceeds-length","shared":true,"probes":3}],
  ["test/built-ins/SharedArrayBuffer/prototype/slice/extensible.js",{"sha256":"3198a11a9c9a5a974b231d21e516a3533ca5e2643289fb7314a657d0941d93b5","profile":"bufferSlice","kind":"extensible","shared":true,"probes":1}],
  ["test/built-ins/SharedArrayBuffer/prototype/slice/negative-end.js",{"sha256":"e78ecfa52de62961b871b45d7559cbd66f1c497633527f49346257ef8b80e019","profile":"bufferSlice","kind":"negative-end","shared":true,"probes":3}],
  ["test/built-ins/SharedArrayBuffer/prototype/slice/negative-start.js",{"sha256":"7d6627f05409f96205fd82365ec7fa1a2eea48f62f9438fc9ad6ac9f1dc48a12","profile":"bufferSlice","kind":"negative-start","shared":true,"probes":3}],
  ["test/built-ins/SharedArrayBuffer/prototype/slice/number-conversion.js",{"sha256":"1d97f4bb81881b555c5301276b3b8c781c45522522f1f1354fa49e0fa4755931","profile":"bufferSlice","kind":"number-conversion","shared":true,"probes":1}],
  ["test/built-ins/SharedArrayBuffer/prototype/slice/start-default-if-absent.js",{"sha256":"fbedf4e2195bccf8b899554d9b0d628d0f79b0a0cd54005621bacb0f7b31f3bf","profile":"bufferSlice","kind":"start-default-if-absent","shared":true,"probes":1}],
  ["test/built-ins/SharedArrayBuffer/prototype/slice/start-default-if-undefined.js",{"sha256":"6bb71eb125f5a97c69dcb545adc8ede6a3673eff1d4f8bdf10ed894dab60b0a3","profile":"bufferSlice","kind":"start-default-if-undefined","shared":true,"probes":1}],
  ["test/built-ins/SharedArrayBuffer/prototype/slice/start-exceeds-end.js",{"sha256":"e3fb7d40076507e37c47811dc5a76de1dcd781b540470dfaace072008e509878","profile":"bufferSlice","kind":"start-exceeds-end","shared":true,"probes":1}],
  ["test/built-ins/SharedArrayBuffer/prototype/slice/start-exceeds-length.js",{"sha256":"72219c1e96d13d45e678142b02a49f4d020e17a69f6371ce13728aa6a3c6d345","profile":"bufferSlice","kind":"start-exceeds-length","shared":true,"probes":3}],
  ["test/built-ins/SharedArrayBuffer/prototype/slice/this-is-arraybuffer.js",{"sha256":"86438089eb46cce21d7fa30bee975bd3042cb5ce9f5af6ab6c46c27b94ef1fc8","profile":"bufferSlice","kind":"this-is-arraybuffer","shared":true,"probes":1}],
  ["test/built-ins/SharedArrayBuffer/prototype/slice/tointeger-conversion-end.js",{"sha256":"c43a434d319d70e4d42293bf6810d35ffd8fc5f06f23ca04e999f522ba792a78","profile":"bufferSlice","kind":"tointeger-conversion-end","shared":true,"probes":2}],
  ["test/built-ins/SharedArrayBuffer/prototype/slice/tointeger-conversion-start.js",{"sha256":"b60e1ccfcc6bac72fbc3e2c5a505ddd7993591c72942656d837ddd96cc2052e7","profile":"bufferSlice","kind":"tointeger-conversion-start","shared":true,"probes":2}],
  ["test/built-ins/SharedArrayBuffer/prototype/slice/zero-length-buffer.js",{"sha256":"cfbb8c1766ee7b87a53e5b9d072d540d591d874fe7d5e614409519f3169c4dbc","profile":"bufferSlice","kind":"zero-length-buffer","shared":true,"probes":4}],
]);

const profiles = new Map([["bufferSlice",{modes:["sloppy","strict"],flags:[]}]]);
export const { verifyEval, permitsEval, requireSource, trace } = pinned(cases,profiles);


function details({kind,shared}) {
  const family = shared ? "SharedArrayBuffer" : "ArrayBuffer";
  const m = x => "\x60this\x60 value is "+x;
  const invalid = names => names.map(receiver => ({receiver,message:m(receiver)}));
  const call = (args,count,label) => ({args,count,...(label ? {message:"slice("+label+")"} : {})});
  switch (kind) {
    case "context-is-not-arraybuffer-object": return invalid(["Object","Array"]);
    case "context-is-not-object": return invalid(["undefined","null","Boolean","String","Symbol","Number"]);
    case "this-is-sharedarraybuffer":
      return [{receiver:"SharedArrayBuffer",message:"\x60this\x60 value cannot be a SharedArrayBuffer"}];
    case "this-is-arraybuffer":
      return [{receiver:"ArrayBuffer",message:"\x60this\x60 value cannot be an ArrayBuffer"}];
    case "extensible": return [];
    case "end-default-if-absent": return [call([6],2)];
    case "end-default-if-undefined": return [call([6,undefined],2)];
    case "end-exceeds-length": return [call([1,12],7,"1, 12"),
      call([2,2**32],6,"2, 0x100000000"),call([3,Infinity],5,"3, Infinity")];
    case "negative-end": return [call([2,-4],2,"2, -4"),call([2,-10],0,"2, -10"),
      call([2,-Infinity],0,"2, -Infinity")];
    case "negative-start": return [call([-5,6],3,"-5, 6"),call([-12,6],6,"-12, 6"),
      call([-Infinity,6],6,"-Infinity, 6")];
    case "number-conversion": return [{effects:true,count:8}];
    case "start-default-if-absent": return [call([],8)];
    case "start-default-if-undefined": return [call([undefined,6],6)];
    case "start-exceeds-end": return [call([5,4],0)];
    case "start-exceeds-length": return [call([10,8],0,"10, 8"),
      call([2**32,7],0,"0x100000000, 7"),call([Infinity,6],0,"+Infinity, 6")];
    case "tointeger-conversion-end": return [call([0,4.5],4,"0, 4.5"),call([0,NaN],0,"0, NaN")];
    case "tointeger-conversion-start": return [call([4.5,8],4,"4.5, 8"),call([NaN,8],8,"NaN, 8")];
    case "zero-length-buffer": return [
      {distinct:true,args:[],count:0,message:"slice on empty "+family+" creates new object"},
      ...[[0],[0,0],[-100,100]].map(args => ({args,count:0,
        message:"slice("+args.join(", ")+") on empty "+family}))];
    default: assert.fail(kind);
  }
}

function original(ctx,spec) {
  if (spec.kind !== "zero-length-buffer") return ctx.arrayBuffer;
  return new Script(spec.shared ? "sharedArrayBuffer" : "arrayBuffer").runInContext(ctx,{timeout:500});
}

function checkBlock(ctx,path,spec,obj,n) {
  const proto = (spec.shared ? ctx.SharedArrayBuffer : ctx.ArrayBuffer).prototype;
  assert.equal(Object.getPrototypeOf(obj),proto,path);
  assert.equal(Reflect.apply(Object.getOwnPropertyDescriptor(proto,"byteLength").get,obj,[]),n,path);
  assert.equal(obj[spec.shared ? "growable" : "resizable"],false,path);
  for (const b of new ctx.Uint8Array(obj)) assert.equal(b,0,path);
}

function wrong(ctx,path,type,self) {
  switch (type) {
    case "undefined": return assert.equal(self,undefined,path);
    case "null": return assert.equal(self,null,path);
    case "String": return assert.equal(self,"",path);
    case "Boolean": return assert.equal(self,true,path);
    case "Symbol": return assert.equal(typeof self,"symbol",path);
    case "Number": return assert.equal(self,1,path);
    case "Object":
      assert.equal(Object.getPrototypeOf(self),ctx.Object.prototype,path);
      return assert.equal(Reflect.ownKeys(self).length,0,path);
    case "Array":
      assert.equal(Object.getPrototypeOf(self),ctx.Array.prototype,path);
      return assert.equal(self.length,0,path);
    case "ArrayBuffer": return checkBlock(ctx,path,{shared:false},self,0);
    case "SharedArrayBuffer": return checkBlock(ctx,path,{shared:true},self,0);
    default: assert.fail(path);
  }
}

function auxiliary(ctx,path,spec,calls) {
  const proto = (spec.shared ? ctx.SharedArrayBuffer : ctx.ArrayBuffer).prototype;
  const events = [];
  if (spec.kind === "extensible") {
    ctx.Object.isExtensible = new Proxy(ctx.Object.isExtensible,{
      apply(fn,self,args) {
        const result = Reflect.apply(fn,self,args);
        events.push({self,args:[...args],result});
        return result;
      }
    });
    return output => {
      assert.equal(output,undefined,path);
      assert.equal(events.length,1,path);
      const [hit] = events;
      assert.equal(hit.self,ctx.Object,path);
      assert.equal(hit.args.length,1,path);
      assert.equal(hit.args[0],proto.slice,path);
      assert.equal(hit.result,true,path);
    };
  }
  proto.slice = new Proxy(proto.slice,{
    apply(fn,self,args) {
      const e = {self,args:[...args],conversions:[]};
      events.push(e);
      if (spec.kind === "number-conversion") {
        for (const [i,x] of e.args.entries()) {
          x.valueOf = new Proxy(x.valueOf,{
            apply(f,receiver,argv) {
              const before = ctx.log;
              const result = Reflect.apply(f,receiver,argv);
              e.conversions.push({i,correct:receiver===x,arity:argv.length,before,result,after:ctx.log});
              return result;
            }
          });
        }
      }
      try {
        e.result = Reflect.apply(fn,self,args);
        return e.result;
      } catch (err) {
        e.error = err;
        throw err;
      }
    }
  });
  return output => {
    assert.equal(output,undefined,path);
    assert.equal(events.length,calls.length,path);
    const seen = new Set();
    for (const [i,e] of events.entries()) {
      const c = calls[i];
      if (c.receiver) {
        assert.equal(e.args.length,0,path);
        wrong(ctx,path,c.receiver,e.self);
        assert.equal(Object.getPrototypeOf(e.error),ctx.TypeError.prototype,path);
        assert.equal(Object.hasOwn(e,"result"),false,path);
        continue;
      }
      assert.equal(Object.hasOwn(e,"error"),false,path);
      assert.equal(e.self,original(ctx,spec),path);
      assert.notEqual(e.result,e.self,path);
      assert.equal(seen.has(e.result),false,path);
      seen.add(e.result);
      if (c.effects) {
        assert.equal(e.args.length,2,path);
        assert.equal(e.args[0],ctx.start,path);
        assert.equal(e.args[1],ctx.end,path);
        assert.deepEqual(e.conversions,[
          {i:0,correct:true,arity:0,before:"",result:0,after:"start-"},
          {i:1,correct:true,arity:0,before:"start-",result:8,after:"start-end"}
        ],path);
      } else assert.deepEqual(e.args,c.args,path);
      checkBlock(ctx,path,spec,e.self,spec.kind === "zero-length-buffer" ? 0 : 8);
      checkBlock(ctx,path,spec,e.result,c.count);
    }
    if (seen.size && !calls.at(-1).effects)
      assert.equal(new Script("result").runInContext(ctx,{timeout:500}),events.at(-1).result,path);
  };
}

function monitor(ctx,row,mode,spec,source) {
  requireSource(row,spec,source);
  const {path} = row;
  const calls = details(spec);
  const checks = literalProbes(ctx,path);
  const pairs = [];
  ctx.assert.notSameValue = new Proxy(ctx.assert.notSameValue,{
    apply(fn,self,args) {
      const result = Reflect.apply(fn,self,args);
      assert.equal(result,undefined,path);
      pairs.push([...args]);
      return result;
    }
  });
  return output => {
    assert.equal(output,undefined,path);
    if (spec.kind === "extensible") checks.truth();
    for (const c of calls) {
      if (c.distinct) {
        assert.equal(pairs.length,1,path);
        const [args] = pairs;
        assert.equal(args.length,3,path);
        assert.equal(args[1],original(ctx,spec),path);
        assert.notEqual(args[0],args[1],path);
        assert.equal(args[2],c.message,path);
        checkBlock(ctx,path,spec,args[0],0);
        checkBlock(ctx,path,spec,args[1],0);
      } else if (c.receiver) checks.throws(ctx.TypeError,c.message);
      else if (c.effects) {
        checks.same("start-end");
        assert.equal(ctx.log,"start-end",path);
      } else checks.same(c.count,...(c.message ? [c.message] : []));
    }
    assert.equal(pairs.length,spec.kind === "zero-length-buffer" ? 1 : 0,path);
    checks.finish(spec.probes-pairs.length);
    trace(row,mode,spec,source,fresh => auxiliary(fresh,path,spec,calls));
  };
}

export const bufferSlice = makeObserver(cases,monitor);
