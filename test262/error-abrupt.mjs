import assert from "node:assert/strict";
import { makeObserver } from "./try-flow.mjs";
import { pinned } from "./function-checked.mjs";


const cases = new Map([
  ["test/built-ins/Error/error-message-tostring-symbol.js",{"sha256":"df2ba8aa0fc43ee8a2d9391f7df247ad75f61b2c20057c206e3b62bb969c3fe4","kind":"ctors","probes":1,"profile":"errorAbrupt","names":["Error"],"symbol":true}],
  ["test/built-ins/Error/error-message-tostring-toprimitive.js",{"sha256":"576510282754135fc76079521183d951ccdd2a14a29f72ecc0902ab09115bfde","kind":"ctors","probes":1,"profile":"errorAbrupt","names":["Error"]}],
  ["test/built-ins/Error/prototype/toString/called-as-function.js",{"sha256":"620cc47e09a496a8ad345fcb8d7b3b988f2b6df10af50094491a5a13b2184110","kind":"bare","probes":1,"profile":"errorAbrupt"}],
  ["test/built-ins/Error/prototype/toString/invalid-receiver.js",{"sha256":"9b34d474b40bc3d7a422dba907f1243f84b334b1a37632b44b082477842d7aba","kind":"primitive","probes":6,"profile":"errorAbrupt"}],
  ["test/built-ins/Error/prototype/toString/tostring-get-throws.js",{"sha256":"6798b02ea7dcf899d1de43a0caf87594e746ed6b55986ddbe5d0b6b77f6655c4","kind":"getter","probes":2,"profile":"errorAbrupt"}],
  ["test/built-ins/Error/prototype/toString/tostring-message-throws-symbol.js",{"sha256":"d6cbfbebe4051b39929d0e13df4eaa9d467d03e1f435dc0fc854dd8e5e455603","kind":"message","probes":1,"profile":"errorAbrupt","symbol":true}],
  ["test/built-ins/Error/prototype/toString/tostring-message-throws-toprimitive.js",{"sha256":"e710d25de0d52a06d134950ac6facb0c76870f161d005b2414f0fe27a48f6964","kind":"message","probes":1,"profile":"errorAbrupt"}],
  ["test/built-ins/NativeErrors/nativeerror-tostring-message-throws-symbol.js",{"sha256":"baa07c54f981a37a28103872645a61020bbc63fb3487925101a1951283a36cc8","kind":"ctors","probes":6,"profile":"errorAbrupt","names":["EvalError","RangeError","ReferenceError","SyntaxError","TypeError","URIError"],"symbol":true}],
  ["test/built-ins/NativeErrors/nativeerror-tostring-message-throws-toprimitive.js",{"sha256":"9a95ac4948208eccdab3ed8fefa2d229c07b70d3085aafc87a34333a0e3ca645","kind":"ctors","probes":6,"profile":"errorAbrupt","names":["EvalError","RangeError","ReferenceError","SyntaxError","TypeError","URIError"]}],
]);

const profiles = new Map([
  ["errorAbrupt",{flags:[],modes:["sloppy","strict"]}],
]);
export const { verifyEval, requireSource, trace } = pinned(cases,profiles);

function bare(ctx,path,method) {
  assert.equal(ctx.toString,method,path);
  for (const key of ["name","message"]) {
    const d = Object.getOwnPropertyDescriptor(ctx,key);
    assert.ok(d && typeof d.get === "function" && d.set === undefined,path);
    assert.equal(d.enumerable,false,path);
    assert.equal(d.configurable,false,path);
  }
}

function bad(v,spec,path) {
  if (spec.symbol) {
    assert.equal(typeof v,"symbol",path);
    assert.equal(v.description,undefined,path);
    return;
  }
  const keys = spec.kind === "ctors" ? ["toString","valueOf"] : ["valueOf","toString"];
  assert.deepEqual(Reflect.ownKeys(v),keys,path);
  for (const k of keys) assert.deepEqual(Object.getOwnPropertyDescriptor(v,k),
    {value:undefined,enumerable:true,configurable:true,writable:true},path);
}

function traceCalls(row,mode,spec,source) {
  const {path} = row;
  trace(row,mode,spec,source,ctx => {
    const ctor = spec.kind === "ctors";
    const expected = spec.kind === "getter" ? ctx.Test262Error : ctx.TypeError;
    const names = spec.names ?? ["toString"];
    const seen = new Set();
    let entered = 0, exited = 0, getters = 0;
    for (const name of names) {
      const owner = ctor ? ctx : ctx.Error.prototype;
      owner[name] = new Proxy(owner[name],{
        apply(fn,self,args) {
          const i = entered++;
          assert.ok(i < spec.probes,path);
          assert.equal(exited,i,path);
          assert.equal(args.length,ctor ? 1 : 0,path);
          if (ctor) {
            assert.equal(spec.names[i],name,path);
            assert.equal(self,undefined,path);
            bad(args[0],spec,path);
          } else if (spec.kind === "getter") {
            const key = ["name","message"][i];
            assert.deepEqual(Reflect.ownKeys(self),[key],path);
            const d = Object.getOwnPropertyDescriptor(self,key);
            assert.ok(typeof d.get === "function" && d.set === undefined,path);
            assert.equal(d.configurable,true,path);
            assert.equal(d.enumerable,true,path);
            Object.defineProperty(self,key,{ ...d, get:new Proxy(d.get,{
              apply(getter,receiver,argv) {
                assert.equal(getters++,i,path);
                assert.equal(receiver,self,path);
                assert.equal(argv.length,0,path);
                return Reflect.apply(getter,receiver,argv);
              }
            }) });
          } else if (spec.kind === "message") {
            assert.deepEqual(Reflect.ownKeys(self),["message"],path);
            const d = Object.getOwnPropertyDescriptor(self,"message");
            assert.ok(d.writable && d.configurable && d.enumerable,path);
            bad(d.value,spec,path);
          } else if (spec.kind === "bare") {
            assert.equal(self,undefined,path);
          } else if (i === 5) {
            assert.equal(typeof self,"symbol",path);
            assert.equal(self.description,undefined,path);
          } else assert.equal(self,[undefined,null,1,true,"string"][i],path);
          const subject = ctor ? args[0] : self;
          assert.ok(!seen.has(subject),path);
          seen.add(subject);
          try {
            Reflect.apply(fn,self,args);
          } catch (e) {
            assert.equal(Object.getPrototypeOf(e),expected.prototype,path);
            if (spec.kind === "getter") assert.equal(e.message,"",path);
            exited++;
            throw e;
          }
          assert.fail(path);
        }
      });
    }
    // Instrumenting a direct call to TypeError shadows the global binding.
    // Keep assert.throws comparing against the same unwrapped intrinsic.
    if (ctor && names.includes("TypeError")) {
      const proxy = ctx.TypeError;
      ctx.assert.throws = new Proxy(ctx.assert.throws,{
        apply(fn,self,args) {
          assert.equal(args[0],proxy,path);
          args[0] = expected;
          return Reflect.apply(fn,self,args);
        }
      });
    }
    return output => {
      assert.equal(output,undefined,path);
      assert.equal(entered,spec.probes,path);
      assert.equal(exited,spec.probes,path);
      assert.equal(getters,spec.kind === "getter" ? spec.probes : 0,path);
    };
  });
}

function monitor(ctx,row,mode,spec,source) {
  requireSource(row,spec,source);
  const {path} = row;
  const expected = spec.kind === "getter" ? ctx.Test262Error : ctx.TypeError;
  const method = ctx.Error.prototype.toString;
  let passed = 0;
  ctx.assert.throws = new Proxy(ctx.assert.throws,{
    apply(fn,self,args) {
      assert.equal(self,ctx.assert,path);
      assert.equal(args.length,spec.kind === "bare" ? 2 : 3,path);
      assert.equal(args[0],expected,path);
      assert.equal(typeof args[1],"function",path);
      if (args.length === 3) assert.equal(typeof args[2],"string",path);
      if (spec.kind === "primitive") {
        const text = ["undefined","null","1","true","string","Symbol()"][passed];
        assert.equal(args[2],"Error.prototype.toString.call("+text+")",path);
      }
      const out = Reflect.apply(fn,self,args);
      assert.equal(out,undefined,path);
      passed++;
      return out;
    }
  });
  return out => {
    assert.equal(out,undefined,path);
    assert.equal(passed,spec.probes,path);
    if (spec.kind === "bare") bare(ctx,path,method);
    traceCalls(row,mode,spec,source);
  };
}

export const errorAbrupt = makeObserver(cases,monitor);
