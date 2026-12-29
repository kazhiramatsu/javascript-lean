import assert from "node:assert/strict";
import { makeObserver } from "./try-flow.mjs";
import { literalProbes } from "./literal-probes.mjs";
import { pinned } from "./function-checked.mjs";

const cases = new Map([
  ["test/built-ins/ArrayBuffer/init-zero.js",{"sha256":"6a6c19e8ccb5d8f6c6fdd79d2f165e0a5ef67fe94c85f0a71c1c1d3b42fd1e7f","kind":"init-zero","profile":"bufferBuild","shared":false,"probes":9}],
  ["test/built-ins/ArrayBuffer/length-is-absent.js",{"sha256":"8e84f5eb6bd4295e1c3b34de2c198d3ddb2516cf5ff87a0ea89211d75a4ea059","kind":"length-is-absent","profile":"bufferBuild","shared":false,"probes":1}],
  ["test/built-ins/ArrayBuffer/length-is-too-large-throws.js",{"sha256":"86156992d6b234a329558b96202bd4bdcff5d40d1d9ceba6798c85f94d47deef","kind":"length-is-too-large-throws","profile":"bufferBuild","shared":false,"probes":2}],
  ["test/built-ins/ArrayBuffer/negative-length-throws.js",{"sha256":"0dfbacf225a15430670edd4ba1281bc5b89e3621daa5b97f683b33dc1979bc14","kind":"negative-length-throws","profile":"bufferBuild","shared":false,"probes":3}],
  ["test/built-ins/ArrayBuffer/options-maxbytelength-diminuitive.js",{"sha256":"f357d7ef2a3a21d684c8c14fd9835e37fe4f79c0bff5dfb3aabb139dc5821e41","kind":"options-maxbytelength-diminuitive","profile":"bufferBuild","shared":false,"probes":1}],
  ["test/built-ins/ArrayBuffer/options-maxbytelength-excessive.js",{"sha256":"0b14ea6569c73b5cafd51c663ecef5cb57f4ec43d5c0cbb9d859d7e737107cc2","kind":"options-maxbytelength-excessive","profile":"bufferBuild","shared":false,"probes":1}],
  ["test/built-ins/ArrayBuffer/options-maxbytelength-negative.js",{"sha256":"f2eb03235cf3b89bc87a277e8904405384653782fa062265f01c4e34af2b7ce7","kind":"options-maxbytelength-negative","profile":"bufferBuild","shared":false,"probes":1}],
  ["test/built-ins/ArrayBuffer/options-maxbytelength-object.js",{"sha256":"73fbc9c598cd7b8d2c03c08151ee632b8eed0f0c3b6c82fb58590809ff0c046b","kind":"options-maxbytelength-object","profile":"bufferBuild","shared":false,"probes":4}],
  ["test/built-ins/ArrayBuffer/options-maxbytelength-poisoned.js",{"sha256":"66a3838334ae8a6d88f288e6df3b36f11304a8110b0a65b8fafd0d3d68b21357","kind":"options-maxbytelength-poisoned","profile":"bufferBuild","shared":false,"probes":1}],
  ["test/built-ins/ArrayBuffer/options-maxbytelength-undefined.js",{"sha256":"e3210de3ce023c8f11690058f677b1b3025452e2b900297821cfb68d396699e8","kind":"options-maxbytelength-undefined","profile":"bufferBuild","shared":false,"probes":2}],
  ["test/built-ins/ArrayBuffer/options-non-object.js",{"sha256":"08cb3c010467e99e810c63995a670174a200c23a5308203855712a3e63fb303a","kind":"options-non-object","profile":"bufferBuild","shared":false,"probes":7}],
  ["test/built-ins/ArrayBuffer/return-abrupt-from-length-symbol.js",{"sha256":"6b298b670cc37b2df915441519c58877c2871037f8432f8a6644c685fd64c351","kind":"return-abrupt-from-length-symbol","profile":"bufferBuild","shared":false,"probes":1}],
  ["test/built-ins/ArrayBuffer/return-abrupt-from-length.js",{"sha256":"a2a6d5fdd155039a4ed28c9671b613acda0b50afe02793ad8dcbb8c746b3e903","kind":"return-abrupt-from-length","profile":"bufferBuild","shared":false,"probes":1}],
  ["test/built-ins/ArrayBuffer/undefined-newtarget-throws.js",{"sha256":"81f1a6b12993d31d65d2001af5e379a4c89fb80c8dfef84f1785ea6166a56262","kind":"undefined-newtarget-throws","profile":"bufferBuild","shared":false,"probes":2}],
  ["test/built-ins/ArrayBuffer/zero-length.js",{"sha256":"366d75e1df8665bd8d1ae6973c13b02c258bfe0a66625d479ae22fe9e54f0f13","kind":"zero-length","profile":"bufferBuild","shared":false,"probes":2}],
  ["test/built-ins/SharedArrayBuffer/init-zero.js",{"sha256":"506d3b97c8455f7c6b709931acf8ea0e3efcb52350bb6d5f4d9ad35c793eedb1","kind":"init-zero","profile":"bufferBuild","shared":true,"probes":9}],
  ["test/built-ins/SharedArrayBuffer/length-is-absent.js",{"sha256":"cc08293dbf36666baec8cfc311753c1395bbbc776438ca1a87902a31470cb91c","kind":"length-is-absent","profile":"bufferBuild","shared":true,"probes":1}],
  ["test/built-ins/SharedArrayBuffer/length-is-too-large-throws.js",{"sha256":"fe01e6abb3db6d46147ba4ef4cc4fc6b42a7cb692935d9f8168fc6466e6d78a4","kind":"length-is-too-large-throws","profile":"bufferBuild","shared":true,"probes":2}],
  ["test/built-ins/SharedArrayBuffer/negative-length-throws.js",{"sha256":"182fbb83f4364479f3067b4e146f3217921ab8364688b1c06f27cdebea57bde3","kind":"negative-length-throws","profile":"bufferBuild","shared":true,"probes":3}],
  ["test/built-ins/SharedArrayBuffer/options-maxbytelength-diminuitive.js",{"sha256":"9fe886b23161100fe23f1fb35414ccba86300a32e65793bbf8ee06b4b392be4c","kind":"options-maxbytelength-diminuitive","profile":"bufferBuild","shared":true,"probes":1}],
  ["test/built-ins/SharedArrayBuffer/options-maxbytelength-excessive.js",{"sha256":"e8190a54fd39095cb41ced61d8dc4342533959f7ad04ba16dad19234538540c1","kind":"options-maxbytelength-excessive","profile":"bufferBuild","shared":true,"probes":1}],
  ["test/built-ins/SharedArrayBuffer/options-maxbytelength-negative.js",{"sha256":"cdd8bc486d43952b8a3ef529030add4962f9b1410499defe40846ba3ce0a4733","kind":"options-maxbytelength-negative","profile":"bufferBuild","shared":true,"probes":1}],
  ["test/built-ins/SharedArrayBuffer/options-maxbytelength-object.js",{"sha256":"897bb3018f5878807322b8b4d3cabaf109d93f01632a11e4ccbe262606e6c605","kind":"options-maxbytelength-object","profile":"bufferBuild","shared":true,"probes":4}],
  ["test/built-ins/SharedArrayBuffer/options-maxbytelength-poisoned.js",{"sha256":"4502fb4eeab928b46b85e7228675533297be3a0f4f8bc90e4e3bb72780008100","kind":"options-maxbytelength-poisoned","profile":"bufferBuild","shared":true,"probes":1}],
  ["test/built-ins/SharedArrayBuffer/options-maxbytelength-undefined.js",{"sha256":"b45678026629d50418d9df608a0f1ca172a7d0ba89fa948d34231a46567c7e21","kind":"options-maxbytelength-undefined","profile":"bufferBuild","shared":true,"probes":2}],
  ["test/built-ins/SharedArrayBuffer/options-non-object.js",{"sha256":"be18655804da4612626df31e505f28430562f8690729faa581661b30df996bfa","kind":"options-non-object","profile":"bufferBuild","shared":true,"probes":7}],
  ["test/built-ins/SharedArrayBuffer/return-abrupt-from-length-symbol.js",{"sha256":"8090b88997fe74061ce9738cc8ee06ac46d921ab9dc99b9a9ea76cde587d846b","kind":"return-abrupt-from-length-symbol","profile":"bufferBuild","shared":true,"probes":1}],
  ["test/built-ins/SharedArrayBuffer/return-abrupt-from-length.js",{"sha256":"2254d1b843c3c3011b4e3181a9361415f1be03c3a48f450d140275199f3e581f","kind":"return-abrupt-from-length","profile":"bufferBuild","shared":true,"probes":1}],
  ["test/built-ins/SharedArrayBuffer/undefined-newtarget-throws.js",{"sha256":"5e39205dd554a69b0ae1044b9f4ed53a595549127522462e3827f0a7c4a6f2fd","kind":"undefined-newtarget-throws","profile":"bufferBuild","shared":true,"probes":2}],
  ["test/built-ins/SharedArrayBuffer/zero-length.js",{"sha256":"15d0587ebc58f5843eaec34ed1574af000f6be192fb870b47fc6b676551d243d","kind":"zero-length","profile":"bufferBuild","shared":true,"probes":2}],
]);

const profiles = new Map([["bufferBuild",{modes:["sloppy","strict"],flags:[]}]]);
export const { verifyEval, permitsEval, requireSource, trace } = pinned(cases,profiles);


function decide(ctx,kind) {
  const fail = (error,args,...labels) => ({error,args,labels});
  const good = (n,args) => ({n,args});
  const field = (arg,label) => ({...good(0,[0,arg]),option:true,labels:label ? [label] : []});
  const range = args => fail(ctx.RangeError,args);
  switch (kind) {
    case "length-is-absent": return [good(0,[])];
    case "length-is-too-large-throws": return [
      fail(ctx.RangeError,[2**53],"\x60length\x60 parameter is too large"),
      fail(ctx.RangeError,[Infinity],"\x60length\x60 parameter is positive Infinity")];
    case "negative-length-throws": return [-1,-1.1,-Infinity].map(x => range([x]));
    case "options-maxbytelength-diminuitive": return [range([1,{maxByteLength:0}])];
    case "options-maxbytelength-excessive": return [range([0,{maxByteLength:2**53}])];
    case "options-maxbytelength-negative": return [range([0,{maxByteLength:-1}])];
    case "options-maxbytelength-object": return [fail(ctx.TypeError,[0,"options"])];
    case "options-maxbytelength-poisoned": return [fail(ctx.Test262Error,[0,"options"])];
    case "options-maxbytelength-undefined": return [field({}),field({maxByteLength:undefined})];
    case "options-non-object": return [
      field(null,"null"),field(true,"boolean"),field("sym3","symbol"),field(1n,"bigint"),
      field("string","string"),field(9,"number"),field(undefined,"undefined")];
    case "return-abrupt-from-length-symbol":
      return [fail(ctx.TypeError,["sym"],"\x60length\x60 parameter is a Symbol")];
    case "return-abrupt-from-length": return [fail(ctx.Test262Error,["len"])];
    case "undefined-newtarget-throws": return [[],[10]].map(args => ({...fail(ctx.TypeError,args),apply:true}));
    case "zero-length": return [good(0,[+0]),good(0,[-0])];
    case "init-zero": return [good(9,[9])];
    default: assert.fail(kind);
  }
}

function checkArg(ctx,path,arg,wanted) {
  if (wanted === "sym3" || wanted === "sym") {
    assert.equal(typeof arg,"symbol",path);
    assert.equal(arg.description,wanted === "sym3" ? "3" : undefined,path);
    if (wanted === "sym") assert.equal(arg,ctx.s,path);
  } else if (wanted === "options" || wanted === "len") {
    assert.equal(arg,ctx[wanted],path);
  } else if (typeof wanted === "object" && wanted !== null) {
    assert.equal(Object.getPrototypeOf(arg),ctx.Object.prototype,path);
    assert.deepEqual(Reflect.ownKeys(arg),Reflect.ownKeys(wanted),path);
    for (const key of Object.keys(wanted))
      assert.equal(Object.getOwnPropertyDescriptor(arg,key).value,wanted[key],path);
  } else assert.equal(arg,wanted,path);
}

// The original runs only instrument Test262 assertions. In this independent
// realm record native calls, returned identities, and abrupt completions at
// the boundary of the poison getter or numeric coercion callback.
function traceInputs(ctx,path,kind,event) {
  function wrap(obj,key,accessor=false) {
    const d = Object.getOwnPropertyDescriptor(obj,key);
    const member = accessor ? "get" : "value";
    const hook = new Proxy(d[member],{
      apply(fn,self,args) {
        const hit = {key,receiver:self===obj,arity:args.length};
        event.hooks.push(hit);
        try {
          hit.result = Reflect.apply(fn,self,args);
          return hit.result;
        } catch (err) {
          hit.error = err;
          throw err;
        }
      }
    });
    Object.defineProperty(obj,key,{...d,[member]:hook});
  }
  if (kind === "return-abrupt-from-length") wrap(ctx.len,"valueOf");
  if (kind === "options-maxbytelength-poisoned") wrap(ctx.options,"maxByteLength",true);
  if (kind === "options-maxbytelength-object") {
    wrap(ctx.options.maxByteLength,"valueOf");
    wrap(ctx.options.maxByteLength,"toString");
  }
}

function traceHooks(ctx,path,kind,event) {
  const names = kind === "return-abrupt-from-length" ? ["valueOf"] :
    kind === "options-maxbytelength-poisoned" ? ["maxByteLength"] :
    kind === "options-maxbytelength-object" ? ["valueOf","toString"] : [];
  assert.deepEqual(event.hooks.map(h => h.key),names,path);
  for (const hook of event.hooks) {
    assert.equal(hook.receiver,true,path);
    assert.equal(hook.arity,0,path);
    if (names.length === 1) {
      assert.equal(hook.error,event.error,path);
      assert.equal(Object.getPrototypeOf(hook.error),ctx.Test262Error.prototype,path);
    } else {
      assert.equal(Object.getPrototypeOf(hook.result),ctx.Object.prototype,path);
      assert.equal(Reflect.ownKeys(hook.result).length,0,path);
    }
  }
  if (names.length === 2) {
    assert.deepEqual([...ctx.log],names,path);
    assert.notEqual(event.hooks[0].result,event.hooks[1].result,path);
  }
}

function auxiliary(ctx,path,spec) {
  const {kind,shared} = spec;
  const holder = shared ? "SharedArrayBuffer" : "ArrayBuffer";
  const C = ctx[holder], proto=C.prototype;
  const expected = decide(ctx,kind);
  const calls=[],reads=[];
  const size = Object.getOwnPropertyDescriptor(proto,"byteLength").get;
  const flag = Object.getOwnPropertyDescriptor(proto,shared ? "growable" : "resizable").get;
  function invoke(constructing,fn,self,args) {
    const event = {constructing,args:[...args],hooks:[]};
    calls.push(event);
    traceInputs(ctx,path,kind,event);
    try {
      event.result = constructing ? Reflect.construct(fn,args,fn) : Reflect.apply(fn,self,args);
      return event.result;
    } catch (error) {
      event.error = error;
      throw error;
    }
  }
  ctx[holder] = new Proxy(C,{
    apply(fn,self,args) { return invoke(false,fn,self,args); },
    construct(fn,args,target) {
      assert.equal(target,ctx[holder],path);
      return invoke(true,fn,undefined,args);
    }
  });
  if (kind === "init-zero") {
    const proto = ctx.DataView.prototype;
    proto.getUint8 = new Proxy(proto.getUint8,{
      apply(fn,self,args) {
        const result = Reflect.apply(fn,self,args);
        reads.push({self,args:[...args],result});
        return result;
      }
    });
  }
  return completion => {
    assert.equal(completion,undefined,path);
    assert.equal(calls.length,expected.length,path);
    const made = new Set();
    for (const [i,event] of calls.entries()) {
      const plan = expected[i];
      assert.equal(event.constructing,!plan.apply,path);
      assert.equal(event.args.length,plan.args.length,path);
      plan.args.forEach((arg,j) => checkArg(ctx,path,event.args[j],arg));
      if (plan.error) {
        assert.equal(Object.getPrototypeOf(event.error),plan.error.prototype,path);
        assert.equal(Object.hasOwn(event,"result"),false,path);
      } else {
        const obj = event.result;
        assert.equal(Object.getPrototypeOf(obj),proto,path);
        assert.equal(Reflect.apply(size,obj,[]),plan.n,path);
        assert.equal(Reflect.apply(flag,obj,[]),false,path);
        assert.equal(made.has(obj),false,path);
        made.add(obj);
      }
      traceHooks(ctx,path,kind,event);
    }
    if (kind === "init-zero") {
      assert.equal(ctx.view.buffer,calls[0].result,path);
      assert.equal(ctx.view.byteLength,9,path);
      assert.equal(reads.length,9,path);
      for (const [i,hit] of reads.entries()) {
        assert.equal(hit.self,ctx.view,path);
        assert.deepEqual(hit.args,[i],path);
        assert.equal(hit.result,0,path);
      }
    }
    if (kind === "zero-length") {
      assert.equal(ctx.positiveZero,calls[0].result,path);
      assert.equal(ctx.negativeZero,calls[1].result,path);
    }
    if (kind === "length-is-absent") assert.equal(ctx.buffer,calls[0].result,path);
  };
}

function monitor(ctx,row,mode,spec,source) {
  requireSource(row,spec,source);
  const {path} = row;
  const checks = literalProbes(ctx,path);
  const expected = decide(ctx,spec.kind);
  return result => {
    assert.equal(result,undefined,path);
    if (spec.kind === "init-zero") {
      for (let i=0;i<9;i++) checks.same(0,"index "+i);
    } else {
      for (const p of expected) {
        if (p.error) checks.throws(p.error,...p.labels);
        else if (p.option) checks.same(false,...p.labels);
        else checks.same(p.n);
      }
      if (spec.kind === "options-maxbytelength-object") {
        checks.same(2);
        checks.same("valueOf");
        checks.same("toString");
        assert.deepEqual([...ctx.log],["valueOf","toString"],path);
      }
    }
    checks.finish(spec.probes);
    trace(row,mode,spec,source,fresh => auxiliary(fresh,path,spec));
  };
}

export const bufferBuild = makeObserver(cases,monitor);
