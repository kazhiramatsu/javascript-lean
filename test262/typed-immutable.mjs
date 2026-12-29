import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { readFileSync } from "node:fs";
import { isAbsolute } from "node:path";
import { fileURLToPath } from "node:url";
import { Script } from "node:vm";
import { scriptContext } from "./realm.mjs";
import { sha256 } from "./inventory.mjs";
import { factoryRoster } from "./typed-callback.mjs";

const helpers = new Map([
  ["deepEqual.js","b884b27b927d91c62eb9fc7d2ff9d76050d524d8179b9993eda3d5a2d9f86525"],
  ["propertyHelper.js","e2c648048dd2e51b393f1a65391d7348e148ac3646b38f34ae169790f513692e"],
  ["assert.js","206e274ca325eb8a652e3911c3fbd090e2480d11ed7579dc17a5d17a2360ed48"],
  ["sta.js","1930c54af79455c484799f43e9a28e2b2f15c40d0917c9941ca54e26db243f35"],
  ["testTypedArray.js","5123918585ff2c0865126a811d92952fcf75c352fb9f94de2d16477f95c2b0d0"],
  ["compareArray.js","3330423fe116cd96db70077d194471319ae9767ba1c8e2f73d7c133c5204509d"],
]);

// TC39 Immutable ArrayBuffers proposal. A flag here must not change the
// constructor roster of any ordinary Test262 target or host process.
const entry = fileURLToPath(import.meta.url);
const runtime = "v26.15.1";
const enable = "--js-immutable-arraybuffer";
export { runtime as immutableNode, enable as immutableFlag };
const cases = new Map([
  ["test/built-ins/TypedArrayConstructors/internals/DefineOwnProperty/immutable-buffer.js",{profile:"typedImmutableDefine",extra:"deepEqual.js"}],
  ["test/built-ins/TypedArrayConstructors/internals/GetOwnProperty/immutable-buffer.js",{profile:"typedImmutableDescriptor",extra:"propertyHelper.js"}],
  ["test/built-ins/TypedArrayConstructors/internals/Set/immutable-buffer-key-is-canonical-non-strict.js",{profile:"typedImmutableSetSloppy",strict:false,chain:false}],
  ["test/built-ins/TypedArrayConstructors/internals/Set/immutable-buffer-key-is-canonical-prototype-chain-non-strict.js",{profile:"typedImmutableSetSloppy",strict:false,chain:true}],
  ["test/built-ins/TypedArrayConstructors/internals/Set/immutable-buffer-key-is-canonical-prototype-chain-strict.js",{profile:"typedImmutableSetStrict",strict:true,chain:true}],
  ["test/built-ins/TypedArrayConstructors/internals/Set/immutable-buffer-key-is-canonical-strict.js",{profile:"typedImmutableSetStrict",strict:true,chain:false}],
  ["test/built-ins/TypedArrayConstructors/from/custom-ctor-returns-immutable-arraybuffer.js",{profile:"typedImmutableCreate",method:"from"}],
  ["test/built-ins/TypedArrayConstructors/of/custom-ctor-returns-immutable-arraybuffer.js",{profile:"typedImmutableCreate",method:"of"}],
  ["test/built-ins/TypedArray/prototype/filter/speciesctor-destination-backed-by-immutable-buffer.js",{profile:"typedImmutableSpecies",method:"filter",all:true}],
  ["test/built-ins/TypedArray/prototype/map/speciesctor-destination-backed-by-immutable-buffer.js",{profile:"typedImmutableSpecies",method:"map",all:true}],
  ["test/built-ins/TypedArray/prototype/slice/speciesctor-destination-backed-by-immutable-buffer.js",{profile:"typedImmutableSpecies",method:"slice",all:true}],
  ["test/built-ins/TypedArray/prototype/copyWithin/immutable-buffer.js",{profile:"typedImmutableGate",method:"copyWithin"}],
  ["test/built-ins/TypedArray/prototype/fill/immutable-buffer.js",{profile:"typedImmutableGate",method:"fill"}],
  ["test/built-ins/TypedArray/prototype/reverse/immutable-buffer.js",{profile:"typedImmutableGate",method:"reverse"}],
  ["test/built-ins/TypedArray/prototype/set/immutable-buffer.js",{profile:"typedImmutableGate",method:"set"}],
  ["test/built-ins/TypedArray/prototype/sort/immutable-buffer.js",{profile:"typedImmutableGate",method:"sort"}],
]);

export function typedImmutableProfile(path) {
  return cases.get(path)?.profile;
}

export function typedImmutableMetadata(row,profile) {
  assert.ok(profile && profile === typedImmutableProfile(row.path),row.path);
  const features = [...(profile === "typedImmutableSpecies" ? ["Symbol.species"] : []),
    ...(profile === "typedImmutableCreate" ? ["Symbol.iterator"] : []),
    "TypedArray","immutable-arraybuffer"];
  const includes = ["testTypedArray.js","compareArray.js"];
  const {strict,extra} = cases.get(row.path);
  if (extra) includes.push(extra);
  const flags = strict === undefined ? [] : [strict ? "onlyStrict" : "noStrict"];
  const modes = strict === undefined ? ["sloppy","strict"] : [strict ? "strict" : "sloppy"];
  assert.deepEqual([row.phase,row.type,row.flags,row.modes,row.features,row.includes,row.harness],
    ["positive",null,flags,modes,features,includes,["assert.js","sta.js",...includes]],
    row.path);
}

function validate({row,profile,source,scripts,difference}) {
  assert.equal(difference,immutableSetDifference(row.path));
  if (difference) validateImmutableSetDifference(row,profile);
  else typedImmutableMetadata(row,profile);
  assert.equal(sha256(source),row.sha256,row.path);
  for (const name of row.harness) {
    assert.ok(helpers.has(name),name);
    assert.equal(sha256(scripts[name]),helpers.get(name),name);
  }
}

const missing = new Map([
  ["test/built-ins/TypedArrayConstructors/internals/Set/immutable-buffer-key-is-canonical-non-strict.js",
    "d07a5e9742f79c271fccf1f342f60b308c33b617a6e138ed9db566068f8c42d3"],
  ["test/built-ins/TypedArrayConstructors/internals/Set/immutable-buffer-key-is-canonical-prototype-chain-non-strict.js",
    "a99b383edf0539b7f5ea6a6498d2f2aca69f8a477d7fa81b746920cb2094a5af"],
  ["test/built-ins/TypedArrayConstructors/internals/Set/immutable-buffer-key-is-canonical-prototype-chain-strict.js",
    "8cbf492612a04f6cdec150bb5a842617b3302d1c560388abc2947ca0f862ffe6"],
  ["test/built-ins/TypedArrayConstructors/internals/Set/immutable-buffer-key-is-canonical-strict.js",
    "dc8a7c46e36bd785429bcafc8eb8c39d01684ba09365df28b3af0cbca7c6d571"],
]);

export const immutableSetDifference = path => missing.has(path);
export const immutableSetPaths = profile =>
  [...missing.keys()].filter(path => typedImmutableProfile(path) === profile);

export function validateImmutableSetDifference(row,profile) {
  typedImmutableMetadata(row,profile);
  assert.ok(missing.has(row.path),row.path);
  assert.equal(row.sha256,missing.get(row.path),row.path);
}

const claim = "Reflect.set must return false for canonical numeric index string entry [string 10, string 0]";
const inner = claim+" Expected SameValue(«true», «false») to be true";
export const immutableSetMessage = inner+" (Testing with Float64Array and makeImmutableArrayBuffer.)";

function fault(ctx,error,message) {
  assert.ok(error instanceof ctx.Test262Error);
  assert.equal(error.constructor,ctx.Test262Error);
  assert.equal(Object.getPrototypeOf(error),ctx.Test262Error.prototype);
  assert.equal(error.message,message);
}

function mismatch(ctx,script) {
  try {
    script.runInContext(ctx,{timeout:1000});
  } catch (e) {
    fault(ctx,e,immutableSetMessage);
    return e;
  }
  assert.fail("immutable indexed writes now agree or no longer reach the pinned assertion");
}

export function observeImmutableSetDifference({row,source,profile},harness) {
  validateImmutableSetDifference(row,profile);
  return child({row,source,profile},harness,true);
}

export function observeTypedImmutable({row,source,profile},harness) {
  assert.ok(!immutableSetDifference(row.path),"diagnostic-only immutable [[Set]] case");
  return child({row,source,profile},harness,false);
}

function child({row,source,profile},harness,difference) {
  const scripts = Object.fromEntries(row.harness.map(n => [n,harness.get(n)]));
  const input = {row,source,profile,scripts,difference};
  validate(input);
  const exe = process.env.TEST262_TEMPORAL_NODE;
  assert.ok(exe && isAbsolute(exe),"expected pinned Node "+runtime);
  const result = JSON.parse(execFileSync(exe,[enable,"--unhandled-rejections=strict",entry],{
    input:JSON.stringify(input),stdio:"pipe",encoding:"utf8",timeout:profile === "typedImmutableDefine" ? 20000 : 10000,
    env:{...process.env,NODE_OPTIONS:""},
  }));
  assert.deepEqual(result,{hash:row.sha256,profile,modes:row.modes,difference},row.path);
  return row.modes.length;
}

function makeRealm({scripts,row}) {
  const ctx = scriptContext({codeGeneration:{strings:false,wasm:false}});
  assert.equal(typeof ctx.ArrayBuffer.prototype.transferToImmutable,"function");
  for (const name of row.harness) {
    new Script(scripts[name],{filename:"harness/"+name}).runInContext(ctx,{timeout:1000});
  }
  return ctx;
}

function roster(ctx,all) {
  const constructors = [false,true].flatMap(big =>
    factoryRoster(ctx,big,true).map(r => r.ctor));
  assert.deepEqual(Array.from(ctx.allTypedArrayConstructors),constructors);
  factoryRoster(ctx,false,false,true);
  const factories = Array.from(ctx.typedArrayCtorArgFactories);
  assert.equal(factories.at(-1),ctx.makeImmutableArrayBuffer);
  assert.equal(typeof ctx.makeImmutableArrayBuffer,"function");
  return (all ? factories : factories.slice(-1)).flatMap(f =>
    constructors.map(ctor => ({ctor,name:"bound "+f.name})));
}

function instrument(ctx,item,hooks) {
  const visits = roster(ctx,!!item.all);
  let index = 0, active = null, invoked = false, failure;
  const current = () => {
    assert.ok(active,"call outside constructor visit");
    return active;
  };
  const proto = ctx.ArrayBuffer.prototype;
  proto.transferToImmutable = new Proxy(proto.transferToImmutable,{
    apply(f,self,args) {
      const s = current();
      assert.equal(args.length,0);
      assert.equal(self.immutable,false);
      assert.equal(self.detached,false);
      assert.equal(self.resizable,false);
      const bytes = Array.from(new ctx.Uint8Array(self));
      const result = Reflect.apply(f,self,args);
      assert.equal(self.detached,true);
      assert.notEqual(self,result);
      assert.equal(result.immutable,true);
      assert.equal(result.detached,false);
      assert.equal(result.resizable,false);
      assert.deepEqual(Array.from(new ctx.Uint8Array(result)),bytes);
      s.blocks.push(result);
      return result;
    },
  });
  const finish = hooks(ctx,item,current);
  ctx.testWithAllTypedArrayConstructors = new Proxy(ctx.testWithAllTypedArrayConstructors,{
    apply(f,self,args) {
      assert.ok(!invoked);
      invoked = true;
      finish.start?.();
      const [body,...tail] = args;
      if (item.all) assert.equal(tail.length,0);
      else {
        assert.equal(tail.length,2);
        assert.equal(tail[0],null);
        assert.deepEqual(Array.from(tail[1]),["immutable"]);
      }
      const wrapped = new Proxy(body,{
        apply(cb,receiver,pair) {
          const [ctor,factory] = pair;
          const expected = visits[index++];
          assert.ok(expected && !active);
          assert.equal(pair.length,2);
          assert.equal(ctor,expected.ctor);
          assert.equal(factory.name,expected.name);
          const s = active = {ctor,factory:factory.name,blocks:[],args:[],products:[],events:[]};
          const inspect = new Proxy(factory,{
            apply(create,receiver,inputs) {
              assert.equal(inputs.length,1);
              const arg = inputs[0];
              s.args.push(Array.isArray(arg) ? Array.from(arg) : arg);
              const out = Reflect.apply(create,receiver,inputs);
              s.products.push(out);
              return out;
            },
          });
          let out;
          try {
            out = Reflect.apply(cb,receiver,[ctor,inspect]);
          } catch (e) {
            if (!finish.abrupt) throw e;
            finish.abrupt(s,e);
            active = null;
            failure = e;
            throw e;
          }
          assert.equal(out,undefined);
          finish(s);
          active = null;
          return out;
        },
      });
      return Reflect.apply(f,self,[wrapped,...tail]);
    },
  });
  return error => {
    assert.ok(invoked && !active);
    if (finish.abrupt) {
      assert.equal(index,1);
      assert.ok(failure && failure === error);
    } else {
      assert.equal(index,visits.length);
      assert.equal(error,undefined);
    }
  };
}

function assertTypeError(ctx,invoke,onThrow) {
  try {
    invoke();
  } catch (e) {
    assert.equal(Object.getPrototypeOf(e),ctx.TypeError.prototype);
    onThrow(e);
    throw e;
  }
  assert.fail("expected native TypeError");
}

function gate(ctx,{method},current) {
  const expected = ["1","2","3","4"];
  const counts = {copyWithin:3,fill:3,reverse:0,set:2,sort:1};
  const proto = ctx.TypedArray.prototype;
  const cells = s => expected.map(["BigInt64Array","BigUint64Array"].includes(s.ctor.name)
    ? BigInt : Number);
  ctx.assert.throws = new Proxy(ctx.assert.throws,{
    apply(f,self,args) {
      const s = current();
      assert.equal(args[0],ctx.TypeError);
      s.events.push("assert.throws");
      const out = Reflect.apply(f,self,args);
      s.events.push("caught");
      return out;
    },
  });
  proto[method] = new Proxy(proto[method],{
    apply(f,self,args) {
      const s = current(),i = s.calls ?? 0;
      s.calls = i+1;
      assert.equal(Object.getPrototypeOf(self),s.ctor.prototype);
      assert.equal(self.buffer,s.blocks[i]);
      assert.equal(self.buffer.immutable,true);
      assert.equal(self.buffer,s.products[i]);
      assert.equal(args.length,counts[method]);
      assert.deepEqual(Array.from(self),i ? [] : cells(s));
      if (method === "sort") {
        assert.equal(typeof args[0],"function");
        if (i) assert.equal(args[0],s.comparator);
        else s.comparator = args[0];
      }
      const bytes = Array.from(new ctx.Uint8Array(self.buffer));
      if (!i) s.receiver = self;
      s.events.push(method);
      return assertTypeError(ctx,() => Reflect.apply(f,self,args),() => {
        assert.deepEqual(Array.from(new ctx.Uint8Array(self.buffer)),bytes);
        s.events.push("TypeError");
      });
    },
  });
  ctx.assert.compareArray = new Proxy(ctx.assert.compareArray,{
    apply(f,self,args) {
      const s = current();
      const [actual,want] = args;
      if (actual === s.receiver) {
        assert.notEqual(actual,want);
        assert.equal(Object.getPrototypeOf(want),s.ctor.prototype);
        assert.deepEqual(Array.from(actual),cells(s));
        assert.deepEqual(Array.from(want),cells(s));
        s.events.push("preserved");
      } else {
        assert.deepEqual(Array.from(actual),[]);
        assert.deepEqual(Array.from(want),[]);
        s.events.push("silent");
      }
      return Reflect.apply(f,self,args);
    },
  });
  return s => {
    const call = ["assert.throws",method,"TypeError","caught"];
    const sort = method === "sort";
    assert.deepEqual(s.args,sort ? [expected,0] : [expected]);
    assert.equal(s.blocks.length,s.args.length);
    assert.equal(s.calls,s.blocks.length);
    assert.deepEqual(s.events,[...call,...(method === "reverse" ? [] : ["silent"]),
      "preserved",...(sort ? call : [])]);
  };
}

function species(ctx,{method},current) {
  const proto = ctx.TypedArray.prototype;
  const typed = (s,xs) => xs.map(["BigInt64Array","BigUint64Array"].includes(s.ctor.name)
    ? BigInt : Number);
  const before = method === "slice" ? ["start.valueOf","end.valueOf"] :
    method === "filter" ? ["filter index 0","filter index 1"] : [];
  const trace = [...before,"get ta.constructor","get ta.constructor[Symbol.species]",
    "construct result","return result"];

  ctx.Object.defineProperty = new Proxy(ctx.Object.defineProperty,{
    apply(f,self,args) {
      const s = current();
      const [base,key,desc] = args;
      const holder = key === "constructor";
      assert.equal(args.length,3);
      assert.deepEqual(Object.keys(desc),["get"]);
      assert.equal(typeof desc.get,"function");
      if (holder) {
        assert.equal(s.receiver,undefined);
        assert.equal(Object.getPrototypeOf(base),s.ctor.prototype);
        s.receiver = base;
      } else {
        assert.equal(key,ctx.Symbol.species);
        assert.ok(s.receiver && !s.holder);
        assert.equal(Object.getPrototypeOf(base),ctx.Object.prototype);
        s.holder = base;
      }
      const get = new Proxy(desc.get,{
        apply(read,receiver,list) {
          assert.equal(receiver,base);
          assert.equal(list.length,0);
          s.events.push(holder ? "get ta.constructor" : "get ta.constructor[Symbol.species]");
          const result = Reflect.apply(read,receiver,list);
          if (holder) {
            assert.equal(result,s.holder);
            return result;
          }
          assert.equal(typeof result,"function");
          const wrapped = new Proxy(result,{
            construct(ctor,actuals,newTarget) {
              assert.equal(newTarget,wrapped);
              assert.deepEqual(Array.from(actuals),[method === "filter" ? 1 : 2]);
              s.events.push("construct result");
              const out = Reflect.construct(ctor,actuals,newTarget);
              assert.equal(Object.getPrototypeOf(out),s.ctor.prototype);
              assert.equal(out.buffer,s.blocks.at(-1));
              assert.equal(out.buffer.immutable,true);
              assert.notEqual(out.buffer,s.receiver.buffer);
              assert.deepEqual(Array.from(out),typed(s,[3,4]));
              s.result = out;
              s.events.push("return result");
              return out;
            },
          });
          return wrapped;
        },
      });
      return Reflect.apply(f,self,[base,key,{get}]);
    },
  });

  proto[method] = new Proxy(proto[method],{
    apply(f,self,args) {
      const s = current();
      assert.equal(self,s.receiver);
      assert.deepEqual(Array.from(self),typed(s,[1,2]));
      const frozen = s.factory === "bound makeImmutableArrayBuffer";
      assert.equal(self.buffer.immutable,frozen);
      if (frozen) assert.equal(self.buffer,s.blocks[0]);
      assert.equal(s.blocks.length,frozen ? 2 : 1);
      assert.equal(args.length,method === "slice" ? 2 : 1);
      if (method === "slice") {
        args.forEach((obj,i) => {
          obj.valueOf = new Proxy(obj.valueOf,{
            apply(fn,receiver,xs) {
              assert.equal(receiver,obj);
              assert.equal(xs.length,0);
              s.events.push(i ? "end.valueOf" : "start.valueOf");
              const n = Reflect.apply(fn,receiver,xs);
              assert.equal(n,i === 0 ? 0 : 2);
              return n;
            },
          });
        });
      } else {
        args[0] = new Proxy(args[0],{
          apply(fn,receiver,xs) {
            const i = s.events.length;
            assert.equal(method,"filter");
            assert.equal(xs.length,3);
            assert.equal(xs[0],typed(s,[1,2])[i]);
            assert.equal(xs[1],i);
            assert.equal(xs[2],self);
            s.events.push("filter index "+i);
            const keep = Reflect.apply(fn,receiver,xs);
            assert.equal(keep,!i);
            return keep;
          },
        });
      }
      return assertTypeError(ctx,() => Reflect.apply(f,self,args),() => {
        assert.deepEqual(s.events,trace);
        assert.deepEqual(Array.from(s.result),typed(s,[3,4]));
        assert.deepEqual(Array.from(self),typed(s,[1,2]));
        s.events.push("TypeError");
      });
    },
  });

  ctx.assert.compareArray = new Proxy(ctx.assert.compareArray,{
    apply(f,self,args) {
      const s = current();
      assert.deepEqual(Array.from(args[0]),trace);
      assert.deepEqual(Array.from(args[1]),trace);
      s.events.push("compare");
      return Reflect.apply(f,self,args);
    },
  });
  return s => {
    assert.deepEqual(s.args,[["1","2"]]);
    assert.deepEqual(s.events,[...trace,"TypeError","compare"]);
  };
}

function create(ctx,{method},current) {
  const each = method === "from" ? [
    ["get source[Symbol.iterator]","get source.length","construct(1)"],
    ["get source[Symbol.iterator]","call source[Symbol.iterator]","get source iterator.next",
      "source iterator yield 4","get iterationResult.done false","get iterationResult.value 4",
      "source iterator done","get iterationResult.done true","construct(1)"],
  ] : [["construct(2)"]];
  const notReached = () => assert.fail("unexpected read, mapper call or value conversion");
  const get = (base,key,hook) => {
    const d = Object.getOwnPropertyDescriptor(base,key);
    assert.equal(typeof d.get,"function");
    Object.defineProperty(base,key,{...d,get:new Proxy(d.get,{
      apply(f,self,args) {
        assert.equal(self,base);
        assert.equal(args.length,0);
        return hook(Reflect.apply(f,self,args));
      },
    })});
  };

  if (method === "from") {
    ctx.Object.defineProperty = new Proxy(ctx.Object.defineProperty,{
      apply(f,self,args) {
        const s = current();
        const [src,key,desc] = args;
        assert.equal(key,ctx.Symbol.iterator);
        const i = s.phase ?? 0;
        s.src = src;
        if (i === 0) {
          get(src,"length",v => {
            assert.equal(v,1);
            s.events.push("get source.length");
            return v;
          });
          get(src,"0",notReached);
        }
        const getter = new Proxy(desc.get,{
          apply(read,base,list) {
            assert.equal(base,src);
            assert.equal(list.length,0);
            s.events.push("get source[Symbol.iterator]");
            const open = Reflect.apply(read,base,list);
            if (i === 0) {
              assert.equal(open,undefined);
              return open;
            }
            assert.equal(i,1);
            return new Proxy(open,{
              apply(call,receiver,xs) {
                assert.equal(receiver,src);
                assert.equal(xs.length,0);
                s.events.push("call source[Symbol.iterator]");
                const iter = Reflect.apply(call,receiver,xs);
                let turns = 0;
                get(iter,"next",next => {
                  s.events.push("get source iterator.next");
                  return new Proxy(next,{
                    apply(advance,iterator,params) {
                      assert.equal(iterator,iter);
                      assert.equal(params.length,0);
                      const index = turns++;
                      assert.ok(index < 2);
                      const answer = Reflect.apply(advance,iterator,params);
                      s.events.push(index ? "source iterator done" : "source iterator yield 4");
                      get(answer,"done",done => {
                        assert.equal(done,index === 1);
                        s.events.push("get iterationResult.done "+done);
                        return done;
                      });
                      get(answer,"value",v => {
                        assert.equal(index,0);
                        assert.equal(v,"4");
                        s.events.push("get iterationResult.value "+v);
                        return v;
                      });
                      return answer;
                    },
                  });
                });
                return iter;
              },
            });
          },
        });
        return Reflect.apply(f,self,[src,key,{get:getter}]);
      },
    });
  }

  ctx.TypedArray[method] = new Proxy(ctx.TypedArray[method],{
    apply(f,self,args) {
      const s = current(),i = s.phase ?? 0;
      assert.equal(args.length,2);
      assert.equal(typeof self,"function");
      if (i === 0) s.constructorFn = self;
      else assert.equal(self,s.constructorFn);
      if (method === "from") {
        assert.equal(args[0],s.src);
        if (i === 0) s.mapper = args[1];
        else assert.equal(args[1],s.mapper);
        args[1] = new Proxy(args[1],{apply:notReached});
      } else {
        for (const obj of args) obj.valueOf = new Proxy(obj.valueOf,{apply:notReached});
      }
      const wrapped = new Proxy(self,{
        construct(fn,list,newTarget) {
          assert.equal(newTarget,wrapped);
          const n = method === "from" ? 1 : 2;
          assert.deepEqual(Array.from(list),[n]);
          s.events.push("construct("+n+")");
          const out = Reflect.construct(fn,list,newTarget);
          assert.equal(Object.getPrototypeOf(out),s.ctor.prototype);
          assert.equal(out.buffer,s.blocks[0]);
          assert.equal(out.buffer,s.products[0]);
          assert.equal(out.buffer.immutable,true);
          assert.equal(out.length,2);
          if (i === 0) s.custom = out;
          else assert.equal(out,s.custom);
          return out;
        },
      });
      return assertTypeError(ctx,() => Reflect.apply(f,wrapped,args),() => {
        assert.deepEqual(s.events,each[i]);
        assert.ok(Array.from(new ctx.Uint8Array(s.custom.buffer)).every(b => b === 0));
        s.events.push("TypeError");
      });
    },
  });
  ctx.assert.compareArray = new Proxy(ctx.assert.compareArray,{
    apply(f,self,args) {
      const s = current(),i = s.phase ?? 0;
      assert.deepEqual(Array.from(args[0]),each[i]);
      assert.deepEqual(Array.from(args[1]),each[i]);
      assert.deepEqual(s.events,[...each[i],"TypeError"]);
      const result = Reflect.apply(f,self,args);
      s.phase = i+1;
      s.events = [];
      return result;
    },
  });
  return s => {
    assert.deepEqual(s.args,[2]);
    assert.equal(s.blocks.length,1);
    assert.equal(s.phase,each.length);
    assert.deepEqual(s.events,[]);
  };
}

function propertyWrites(ctx,{chain,strict},current) {
  const strings = chain ? ["1","2","3"] : ["1","2"];
  const cells = s => strings.map(["BigInt64Array","BigUint64Array"].includes(s.ctor.name)
    ? BigInt : Number);
  function target(s,view) {
    assert.equal(Object.getPrototypeOf(view),s.ctor.prototype);
    assert.equal(view.buffer,s.blocks[0]);
    assert.equal(view.buffer,s.products[0]);
    assert.deepEqual(Array.from(view),cells(s));
    if (s.view) assert.equal(view,s.view);
    else s.view = view;
  }
  const show = (s,x) => x === s.key ? "key object" : x === s.value ? "value object" : x;
  ctx.Object.create = new Proxy(ctx.Object.create,{
    apply(f,self,args) {
      const out = Reflect.apply(f,self,args);
      if (!ctx.ArrayBuffer.isView(args[0])) return out;
      const s = current();
      assert.ok(chain && !s.receiver);
      target(s,args[0]);
      assert.equal(Object.getPrototypeOf(out),s.view);
      assert.deepEqual(Reflect.ownKeys(out),["2","3"]);
      for (const i of [2,3]) {
        assert.deepEqual(Object.getOwnPropertyDescriptor(out,i),
          {value:undefined,writable:true,configurable:false,enumerable:false});
      }
      s.receiver = out;
      return out;
    },
  });
  ctx.Reflect.set = new Proxy(ctx.Reflect.set,{
    apply(f,self,args) {
      const s = current();
      const [view,k,v] = args;
      target(s,view);
      assert.equal(args.length,chain ? 4 : 3);
      if (chain) assert.equal(args[3],s.receiver);
      s.attempts = (s.attempts ?? 0)+1;
      const last = s.attempts === 8;
      if (last) {
        assert.equal(k,"10");
        assert.equal(v,"0");
        assert.equal(Object.hasOwn(view,k),false);
        if (chain) assert.equal(Object.hasOwn(s.receiver,k),false);
      }
      s.events.push(["reflect",show(s,k),show(s,v)]);
      const out = Reflect.apply(f,self,args);
      assert.equal(out,last);
      target(s,view);
      if (last) {
        assert.equal(Object.hasOwn(view,k),false);
        if (chain) assert.equal(Object.hasOwn(s.receiver,k),false);
      }
      s.events.push(["set",out]);
      return out;
    },
  });
  ctx.assert.throws = new Proxy(ctx.assert.throws,{
    apply(f,self,args) {
      assert.ok(strict);
      assert.equal(args[0],ctx.TypeError);
      const s = current();
      const body = new Proxy(args[1],{
        apply(cb,thisArg,input) {
          s.events.push("assign");
          return assertTypeError(ctx,() => Reflect.apply(cb,thisArg,input),() =>
            s.events.push("TypeError"));
        },
      });
      return Reflect.apply(f,self,[args[0],body,...args.slice(2)]);
    },
  });
  ctx.assert.sameValue = new Proxy(ctx.assert.sameValue,{
    apply(f,self,args) {
      const s = current();
      if (s.attempts === 8) {
        assert.deepEqual(Array.from(args),[true,false,claim]);
        try {
          Reflect.apply(f,self,args);
        } catch (error) {
          fault(ctx,error,inner);
          s.events.push("mismatch");
          s.fault = error;
          throw error;
        }
        assert.fail("expected failing Reflect.set assertion");
      }
      const out = Reflect.apply(f,self,args);
      s.events.push(["same",args[0],args[1]]);
      return out;
    },
  });
  ctx.assert.compareArray = () => assert.fail("unexpected completion");
  const finish = () => assert.fail("expected first constructor to fail");
  finish.abrupt = (s,error) => {
    assert.equal(s.ctor,ctx.Float64Array);
    assert.equal(s.attempts,8);
    assert.equal(s.fault,error);
    fault(ctx,error,inner);
    assert.deepEqual(Array.from(s.log),["key toString","key toString"]);
    assert.deepEqual(s.args,[strings]);
    assert.equal(s.blocks.length,1);
    assert.equal(s.products.length,1);
    target(s,s.view);
    assert.equal(!!s.receiver,chain);
    if (chain) {
      assert.deepEqual(Reflect.ownKeys(s.receiver),["2","3"]);
      for (const i of [2,3]) assert.equal(s.receiver[i],undefined);
    }
    const rows = [
      ["0","1"],[0,"1"],["key object","value object"],["1",cells(s)[0]],[1,cells(s)[0]],
      ["1","0"],[1,"0"],
    ];
    const want = [];
    for (const [k,v] of rows) {
      const hit = true;
      const conversion = k === "key object" ? ["key toString"] : [];
      want.push(["own",k],...conversion,["has",hit],
        ["reflect",k,v],...conversion,["set",false],["same",false,false]);
      if (strict) want.push("assign");
      want.push(...conversion);
      if (strict) want.push("TypeError");
      want.push(["own",k],...conversion,["has",hit],["same",hit,hit]);
      if (chain) want.push(["child",k],...conversion,["has",false],["same",false,false]);
    }
    want.push(["own","10"],["has",false],["reflect","10","0"],["set",true],"mismatch");
    assert.deepEqual(s.events,want);
  };
  // Script-level declarations exist at the point the helper is called.
  // Installing wrappers sooner would let declaration instantiation replace them.
  finish.start = () => {
    assert.equal(ctx.hasReflectSet,ctx.Reflect.set);
    ctx.makeSpy = new Proxy(ctx.makeSpy,{
      apply(f,self,args) {
        const s = current();
        const [log,label,text] = args;
        assert.equal(text,"0");
        if (label === "key") {
          assert.equal(s.log,undefined);
          s.log = log;
        } else {
          assert.equal(label,"value");
          assert.equal(log,s.log);
        }
        assert.equal(s[label],undefined);
        const obj = s[label] = Reflect.apply(f,self,args);
        for (const name of ["toString","valueOf"]) {
          obj[name] = new Proxy(obj[name],{
            apply(g,receiver,input) {
              assert.equal(receiver,obj);
              assert.equal(input.length,0);
              s.events.push(label+" "+name);
              return Reflect.apply(g,receiver,input);
            },
          });
        }
        return obj;
      },
    });
    ctx.unloggedHasOwn = new Proxy(ctx.unloggedHasOwn,{
      apply(f,self,args) {
        const s = current();
        const [obj,k,log] = args;
        assert.equal(log,s.log);
        const child = !!s.receiver && obj === s.receiver;
        if (!child) target(s,obj);
        const old = Array.from(log);
        s.events.push([child ? "child" : "own",show(s,k)]);
        const out = Reflect.apply(f,self,args);
        assert.deepEqual(Array.from(log),old);
        s.events.push(["has",out]);
        return out;
      },
    });
  };
  return finish;
}

function descriptor(ctx,item,current) {
  const pair = ["42","43"];
  const values = s => pair.map(["BigInt64Array","BigUint64Array"].includes(s.ctor.name)
    ? BigInt : Number);
  function check(s,obj,k) {
    assert.equal(Object.getPrototypeOf(obj),s.ctor.prototype);
    assert.equal(obj.buffer,s.blocks[0]);
    assert.equal(obj.buffer,s.products[0]);
    assert.deepEqual(Reflect.ownKeys(obj),["0","1"]);
    assert.deepEqual(Array.from(obj),values(s));
    const desc = {value:values(s)[k],writable:false,enumerable:true,configurable:false};
    assert.deepEqual(Object.getOwnPropertyDescriptor(obj,k),desc);
    return desc;
  }
  ctx.assert.compareArray = new Proxy(ctx.assert.compareArray,{
    apply(f,self,args) {
      assert.deepEqual(Array.from(args[0]),pair);
      assert.deepEqual(Array.from(args[1]),pair);
      current().events.push("strings");
      return Reflect.apply(f,self,args);
    },
  });
  ctx.verifyProperty = new Proxy(ctx.verifyProperty,{
    apply(f,self,args) {
      const s = current();
      const [obj,k,expected] = args;
      assert.equal(k,String(s.index ?? 0));
      if (s.view) assert.equal(s.view,obj);
      else s.view = obj;
      s.key = k;
      assert.deepEqual({...expected},check(s,obj,k));
      s.events.push("verify "+k);
      const out = Reflect.apply(f,self,args);
      assert.equal(out,true);
      check(s,obj,k);
      s.index = Number(k)+1;
      return out;
    },
  });
  const queries = [["isEnumerable",true],["isWritable",false],["isConfigurable",false]];
  for (const [name,want] of queries) {
    ctx[name] = new Proxy(ctx[name],{
      apply(f,self,args) {
        const s = current();
        assert.equal(args[0],s.view);
        assert.equal(args[1],s.key);
        const before = check(s,s.view,s.key);
        const out = Reflect.apply(f,self,args);
        assert.equal(out,want);
        assert.deepEqual(check(s,s.view,s.key),before);
        s.events.push(name);
        return out;
      },
    });
  }
  return s => {
    assert.deepEqual(s.args,[pair]);
    assert.equal(s.blocks.length,1);
    assert.equal(s.products.length,1);
    assert.equal(s.index,2);
    const names = queries.map(([name]) => name);
    assert.deepEqual(s.events,["strings","verify 0",...names,"verify 1",...names]);
  };
}

// Build the descriptor stream independently using bit masks. Keep insertion
// order and SameValue, including the different signs of numeric zero.
function definitionPlan(zero) {
  const names = ["value","configurable","enumerable","writable"];
  const old = [zero,false,true,false];
  const mutations = [undefined,"0",-0];
  const rows = [];
  function emit(mask,edit,bad) {
    const fields = {};
    for (const [i,name] of names.entries()) if (mask & (8>>i)) fields[name] = old[i];
    if (edit >= 8) fields.value = mutations[edit>>3];
    for (let i=1; i<4; i++) if (edit & (8>>i)) fields[names[i]] = !old[i];
    const parts = Object.entries(fields).map(([name,x]) => {
      const text = typeof x === "bigint" ? String(x)+"n" : Object.is(x,-0) ? "-0" : JSON.stringify(x);
      return JSON.stringify(name)+":"+text;
    });
    rows.push({fields,bad,message:"{"+parts.join(",")+"}"});
  }
  for (let mask=0; mask<16; mask++) emit(mask,0,false);
  for (let mask=0; mask<16; mask++) {
    for (let edit=1; edit<24; edit++) {
      if ((mask & edit & 7) || ((mask & 8) && edit >= 8)) continue;
      emit(mask,edit,true);
    }
  }
  assert.equal(rows.length,108);
  return rows;
}

function definitions(ctx,item,current) {
  const plans = [definitionPlan(0),definitionPlan(0n)];
  const big = s => ["BigInt64Array","BigUint64Array"].includes(s.ctor.name);
  function check(s,obj,key) {
    assert.equal(obj,s.sample);
    assert.equal(key,"0");
    assert.equal(obj.buffer,s.blocks[0]);
    assert.equal(obj.buffer,s.products[0]);
    assert.equal(obj.buffer.immutable,true);
    assert.equal(Object.getPrototypeOf(obj),s.ctor.prototype);
    assert.deepEqual(Array.from(obj),big(s) ? [0n,1n] : [0,1]);
    assert.deepEqual(Object.getOwnPropertyDescriptor(obj,key),s.baseline);
  }
  ctx.Object.getOwnPropertyDescriptor = new Proxy(ctx.Object.getOwnPropertyDescriptor,{
    apply(f,self,args) {
      const out = Reflect.apply(f,self,args);
      if (!ArrayBuffer.isView(args[0])) return out;
      const s = current();
      assert.equal(args.length,2);
      assert.equal(self,ctx.Object);
      if (!s.sample) {
        s.sample = args[0];
        s.original = out;
        s.baseline = {value:big(s) ? 0n : 0,writable:false,enumerable:true,configurable:false};
        s.rows = plans[Number(big(s))];
        s.index = 0;
        s.bags = new Set();
      } else assert.notEqual(out,s.original);
      check(s,...args);
      assert.deepEqual({...out},s.baseline);
      s.events.push("G");
      s.actual = out;
      return out;
    },
  });
  for (const host of [ctx.Reflect,ctx.Object]) {
    host.defineProperty = new Proxy(host.defineProperty,{
      apply(f,self,args) {
        if (!ArrayBuffer.isView(args[0])) return Reflect.apply(f,self,args);
        const s = current();
        const [obj,key,desc] = args;
        assert.equal(self,host);
        assert.equal(args.length,3);
        check(s,obj,key);
        if (host === ctx.Reflect) {
          s.row = s.rows[s.index++];
          assert.ok(s.row);
          assert.equal(Object.getPrototypeOf(desc),ctx.Object.prototype);
          assert.ok(!s.bags.has(desc));
          s.bags.add(desc);
          s.desc = desc;
          s.events.push("R");
        } else {
          assert.equal(desc,s.desc);
          s.events.push("O");
        }
        assert.deepEqual(Reflect.ownKeys(desc),Object.keys(s.row.fields));
        assert.deepEqual({...desc},s.row.fields);
        const invoke = () => Reflect.apply(f,self,args);
        if (host === ctx.Object && s.row.bad) {
          return assertTypeError(ctx,invoke,error => {
            assert.equal(error.constructor,ctx.TypeError);
            check(s,obj,key);
            s.events.push("!");
          });
        }
        const result = invoke();
        assert.equal(result,host === ctx.Object ? obj : !s.row.bad);
        check(s,obj,key);
        return result;
      },
    });
  }
  for (const name of ["sameValue","throws","deepEqual"]) {
    ctx.assert[name] = new Proxy(ctx.assert[name],{
      apply(f,self,args) {
        const s = current();
        assert.equal(self,ctx.assert);
        assert.equal(args.length,3);
        const [actual,expected,text] = args;
        if (name === "sameValue") {
          assert.equal(actual,!s.row.bad);
          assert.equal(expected,!s.row.bad);
          assert.equal(text,"Reflect.defineProperty "+s.row.message);
          s.events.push("S");
        } else if (name === "throws") {
          assert.equal(actual,ctx.TypeError);
          assert.equal(typeof expected,"function");
          assert.ok(s.row.bad);
          assert.equal(text,"Object.defineProperty "+s.row.message);
          s.events.push("T");
        } else {
          assert.equal(actual,s.actual);
          assert.equal(expected,s.original);
          assert.deepEqual({...actual},s.baseline);
          assert.deepEqual({...expected},s.baseline);
          const which = s.events.at(-3) === "S" ? "Reflect" : "Object";
          assert.equal(text,"results of "+which+".defineProperty "+s.row.message);
          s.events.push("D");
        }
        const out = Reflect.apply(f,self,args);
        if (name === "throws") s.events.push("t");
        return out;
      },
    });
  }
  const finish = s => {
    assert.equal(s.blocks.length,1);
    assert.equal(s.products.length,1);
    assert.deepEqual(s.args,[["0","1"]]);
    assert.equal(s.index,108);
    assert.equal(s.bags.size,s.index);
    check(s,s.sample,"0");
    const trace = "G"+"RrSGrDOGrD".repeat(16)+"RrSGrDrTO!tGrD".repeat(92);
    assert.equal(s.events.join(""),trace);
  };
  finish.start = () => {
    ctx.reprDesc = new Proxy(ctx.reprDesc,{
      apply(f,self,args) {
        const s = current();
        assert.equal(args.length,1);
        assert.equal(args[0],s.desc);
        const out = Reflect.apply(f,self,args);
        assert.equal(out,s.row.message);
        s.events.push("r");
        return out;
      },
    });
  };
  return finish;
}

const observers = {typedImmutableDefine:definitions,typedImmutableDescriptor:descriptor,
  typedImmutableSetStrict:propertyWrites,
  typedImmutableSetSloppy:propertyWrites,typedImmutableGate:gate,typedImmutableSpecies:species,
  typedImmutableCreate:create};

if (process.argv[1] === entry) {
  const input = JSON.parse(readFileSync(0,"utf8"));
  validate(input);
  assert.equal(process.version,runtime);
  assert.ok(process.execArgv.includes(enable));
  const {row,profile,source} = input;
  const modes = [];
  for (const mode of row.modes) {
    const text = (mode === "strict" ? '"use strict";\n' : "")+source;
    const script = new Script(text,{filename:row.path});
    const plain = makeRealm(input);
    if (input.difference) {
      const original = mismatch(plain,script);
      const ctx = makeRealm(input);
      assert.notEqual(plain.Test262Error,ctx.Test262Error);
      const finish = instrument(ctx,cases.get(row.path),observers[profile]);
      const traced = mismatch(ctx,script);
      assert.equal(traced.message,original.message);
      finish(traced);
    } else {
      const timeout = profile === "typedImmutableDefine" ? 4000 : 1000;
      assert.equal(script.runInContext(plain,{timeout}),undefined);
      const ctx = makeRealm(input);
      const finish = instrument(ctx,cases.get(row.path),observers[profile]);
      assert.equal(script.runInContext(ctx,{timeout}),undefined);
      finish();
    }
    modes.push(mode);
  }
  console.log(JSON.stringify({hash:sha256(source),profile,modes,difference:input.difference}));
}
