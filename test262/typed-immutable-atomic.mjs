import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { readFileSync } from "node:fs";
import { isAbsolute } from "node:path";
import { fileURLToPath } from "node:url";
import { Script } from "node:vm";
import { scriptContext } from "./realm.mjs";
import { sha256 } from "./inventory.mjs";
import { factoryRoster } from "./typed-callback.mjs";

import { immutableNode as runtime, immutableFlag as enable } from "./typed-immutable.mjs";

const helpers = new Map([
  ["assert.js","206e274ca325eb8a652e3911c3fbd090e2480d11ed7579dc17a5d17a2360ed48"],
  ["sta.js","1930c54af79455c484799f43e9a28e2b2f15c40d0917c9941ca54e26db243f35"],
  ["testTypedArray.js","5123918585ff2c0865126a811d92952fcf75c352fb9f94de2d16477f95c2b0d0"],
  ["compareArray.js","3330423fe116cd96db70077d194471319ae9767ba1c8e2f73d7c133c5204509d"],
]);

const entry = fileURLToPath(import.meta.url);
const cases = new Map([
  ["test/built-ins/Atomics/add/immutable-buffer.js",{"kind":"add","sha256":"b3c45d6d45e315350dc4c6ddb8e118960dd32d2225f5f7c942166abd1dcb7c63"}],
  ["test/built-ins/Atomics/and/immutable-buffer.js",{"kind":"and","sha256":"5aa97121f08249e16acfb44816420b5aa35e75520016de158ce581673adcdb53"}],
  ["test/built-ins/Atomics/compareExchange/immutable-buffer.js",{"kind":"compareExchange","sha256":"b74f9d7541e8a28a0add040ded7a270c1594a9abfba9062f9f7d73c8a22c8586"}],
  ["test/built-ins/Atomics/exchange/immutable-buffer.js",{"kind":"exchange","sha256":"7c6b8a15272abc99bc2a1b5989af1db25b85d234527a5452b12c67c49928b1b0"}],
  ["test/built-ins/Atomics/notify/immutable-buffer-returns-0.js",{"kind":"notify","sha256":"82a0cf4cf61cd6a7c32d629b4c297e157fafac48d06eac289af0c2ec62141189"}],
  ["test/built-ins/Atomics/or/immutable-buffer.js",{"kind":"or","sha256":"bd8b751638db907fd740dd3b3d840fd6553b621dac0f8d8a9b02c67bcb845906"}],
  ["test/built-ins/Atomics/store/immutable-buffer.js",{"kind":"store","sha256":"4f1a74aa65800e4fc22bce4d268bfd71aec744d2c04ae82fcd0c83fc5cc89c7d"}],
  ["test/built-ins/Atomics/sub/immutable-buffer.js",{"kind":"sub","sha256":"b7773b765ef69c8a5ea85573b6518530985d385c82892ca3e41431de0596c121"}],
  ["test/built-ins/Atomics/xor/immutable-buffer.js",{"kind":"xor","sha256":"1a593850bcbc359f424d6641d9dd3d7e73a6db676f957180224c2db49f30db2d"}],
]);

export function typedImmutableAtomicProfile(path) {
  return cases.has(path) ? "typedImmutableAtomic" : undefined;
}

export function typedImmutableAtomicMetadata(row,profile) {
  assert.equal(profile,"typedImmutableAtomic",row.path);
  assert.equal(typedImmutableAtomicProfile(row.path),profile,row.path);
  const item = cases.get(row.path);
  assert.equal(row.sha256,item.sha256,row.path);
  const features = [...(item.kind === "notify" ? ["ArrayBuffer"] : []),"Atomics","immutable-arraybuffer"];
  const includes = ["compareArray.js","testTypedArray.js"];
  assert.deepEqual([row.phase,row.type,row.flags,row.modes,row.features,row.includes,row.harness],
    ["positive",null,[],["sloppy","strict"],features,includes,["assert.js","sta.js",...includes]],
    row.path);
}

function validate({row,profile,source,scripts}) {
  typedImmutableAtomicMetadata(row,profile);
  assert.equal(sha256(source),row.sha256,row.path);
  for (const name of row.harness) {
    assert.ok(helpers.has(name),name);
    assert.equal(sha256(scripts[name]),helpers.get(name),name);
  }
  return cases.get(row.path).kind;
}

export function observeTypedImmutableAtomic({row,source,profile},harness) {
  const scripts = Object.fromEntries(row.harness.map(n => [n,harness.get(n)]));
  const input = {row,source,profile,scripts};
  const op = validate(input);
  const exe = process.env.TEST262_TEMPORAL_NODE;
  assert.ok(exe && isAbsolute(exe),"expected pinned Node "+runtime);
  const result = JSON.parse(execFileSync(exe,[enable,"--unhandled-rejections=strict",entry],{
    input:JSON.stringify(input),stdio:"pipe",encoding:"utf8",timeout:10000,
    env:{...process.env,NODE_OPTIONS:""},
  }));
  const visits = (op === "notify" ? 2 : 12) * row.modes.length;
  assert.deepEqual(result,{hash:row.sha256,profile,modes:row.modes,visits,assertions:2*visits},row.path);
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

function roster(ctx) {
  const constructors = [false,true].flatMap(big =>
    factoryRoster(ctx,big,true).map(r => r.ctor));
  assert.deepEqual(Array.from(ctx.allTypedArrayConstructors),constructors);
  factoryRoster(ctx,false,false,true);
  const factories = Array.from(ctx.typedArrayCtorArgFactories);
  assert.equal(factories.at(-1),ctx.makeImmutableArrayBuffer);
  assert.equal(typeof ctx.makeImmutableArrayBuffer,"function");
  assert.equal(constructors.length,12);
  return constructors;
}

// A second fresh realm observes conversions and byte state on the same
// unmodified script. The first realm is always left uninstrumented.
function instrument(ctx,op) {
  const all = roster(ctx);
  const read = op === "notify";
  const constructors = read ? [ctx.Int32Array,ctx.BigInt64Array] : all;
  const log = read ? ["index.valueOf","count.valueOf"] : [];
  const Atomics = ctx.Atomics;
  const proto = ctx.ArrayBuffer.prototype;
  const bytes = b => Array.from(new ctx.Uint8Array(b));
  const own = (obj,key) => Object.getOwnPropertyDescriptor(obj,key);
  const inherited = Object.getPrototypeOf;
  let active, invoked = false, index = 0, assertions = 0;
  function expect(event) {
    assert.ok(active);
    assert.equal(active.next,event);
    return active;
  }

  proto.transferToImmutable = new Proxy(proto.transferToImmutable,{
    apply(f,self,args) {
      const s = expect("transfer");
      assert.equal(args.length,0);
      assert.equal(inherited(self),proto);
      assert.equal(self.immutable,false);
      assert.equal(self.detached,false);
      assert.equal(self.resizable,false);
      assert.equal(self.byteLength,8 * s.ctor.BYTES_PER_ELEMENT);
      s.zeros = Array(self.byteLength).fill(0);
      assert.deepEqual(bytes(self),s.zeros);
      const out = Reflect.apply(f,self,args);
      assert.equal(self.detached,true);
      assert.equal(self.byteLength,0);
      assert.notEqual(self,out);
      assert.equal(inherited(out),proto);
      assert.equal(out.immutable,true);
      assert.equal(out.detached,false);
      assert.equal(out.resizable,false);
      assert.deepEqual(bytes(out),s.zeros);
      s.result = out;
      s.next = "prepared";
      return out;
    },
  });
  Atomics[op] = new Proxy(Atomics[op],{
    apply(f,self,args) {
      const s = expect("invoke");
      assert.equal(self,Atomics);
      assert.equal(args.length,op === "compareExchange" ? 4 : 3);
      const [view,...objects] = args;
      assert.equal(inherited(view),s.ctor.prototype);
      assert.equal(view.buffer,s.result);
      assert.equal(view.byteOffset,0);
      assert.equal(view.byteLength,s.zeros.length);
      assert.equal(view.length,8);
      assert.equal(new Set(objects).size,objects.length);
      for (const [i,obj] of objects.entries()) {
        assert.equal(inherited(obj),ctx.Object.prototype);
        const fn = own(obj,"valueOf").value;
        assert.equal(inherited(fn),ctx.Function.prototype);
        obj.valueOf = new Proxy(fn,{
          apply(method,receiver,values) {
            assert.equal(receiver,obj);
            assert.equal(values.length,0);
            const out = Reflect.apply(method,receiver,values);
            s.called.push([i,out]);
            return out;
          },
        });
      }
      let result, caught;
      try { result = Reflect.apply(f,self,args); }
      catch (error) { caught = error; }
      assert.equal(s.result.detached,false);
      assert.equal(s.result.immutable,true);
      assert.deepEqual(bytes(s.result),s.zeros);
      assert.deepEqual(s.called,read ? [[0,0],[1,1]] : []);
      if (read) {
        assert.equal(caught,undefined);
        assert.equal(result,0);
        s.next = "return";
        return result;
      }
      assert.equal(inherited(caught),ctx.TypeError.prototype);
      s.next = "thrown";
      throw caught;
    },
  });

  for (const name of ["sameValue","throws","compareArray"]) {
    ctx.assert[name] = new Proxy(ctx.assert[name],{
      apply(f,self,args) {
        assert.equal(self,ctx.assert);
        assert.equal(args.length,2);
        if (name === "throws") {
          assert.ok(!read);
          const s = expect("throws");
          assert.equal(args[0],ctx.TypeError);
          assert.equal(typeof args[1],"function");
          s.next = "invoke";
        } else if (name === "sameValue") {
          assert.ok(read);
          expect("return");
          assert.deepEqual(Array.from(args),[0,0]);
        } else {
          expect("compare");
          for (const arr of args) {
            assert.equal(inherited(arr),ctx.Array.prototype);
            assert.deepEqual(Array.from(arr),log);
          }
        }
        const out = Reflect.apply(f,self,args);
        if (name === "throws") expect("thrown");
        ++assertions;
        active.next = name === "compareArray" ? "done" : "compare";
        return out;
      },
    });
  }

  ctx.testWithAllTypedArrayConstructors = new Proxy(ctx.testWithAllTypedArrayConstructors,{
    apply(f,self,args) {
      assert.ok(!invoked);
      invoked = true;
      assert.equal(args.length,3);
      const [body,only,include] = args;
      if (read) assert.deepEqual(Array.from(only),constructors);
      else assert.equal(only,null);
      assert.deepEqual(Array.from(include),["immutable"]);
      const wrapped = new Proxy(body,{
        apply(cb,receiver,pair) {
          const [ctor,factory] = pair;
          assert.equal(pair.length,2);
          assert.ok(!active && index < constructors.length);
          assert.equal(ctor,constructors[index++]);
          assert.equal(factory.name,"bound makeImmutableArrayBuffer");
          const s = active = {ctor,called:[],next:"factory"};
          const inspect = new Proxy(factory,{
            apply(create,receiver,inputs) {
              expect("factory");
              assert.deepEqual(Array.from(inputs),[8]);
              s.next = "transfer";
              const out = Reflect.apply(create,receiver,inputs);
              expect("prepared");
              assert.equal(out,s.result);
              s.next = read ? "invoke" : "throws";
              return out;
            },
          });
          const out = Reflect.apply(cb,receiver,[ctor,inspect]);
          assert.equal(out,undefined);
          expect("done");
          active = undefined;
          return out;
        },
      });
      return Reflect.apply(f,self,[wrapped,only,include]);
    },
  });
  return () => {
    assert.ok(invoked && !active);
    assert.equal(index,constructors.length);
    assert.equal(assertions,index * 2);
    return {index,assertions};
  };
}

if (process.argv[1] === entry) {
  const input = JSON.parse(readFileSync(0,"utf8"));
  const op = validate(input);
  assert.equal(process.version,runtime);
  assert.ok(process.execArgv.includes(enable));
  const {row,profile,source} = input;
  const modes = [];
  let visits = 0, assertions = 0;
  for (const mode of row.modes) {
    const text = (mode === "strict" ? '"use strict";\n' : "")+source;
    const script = new Script(text,{filename:row.path});
    const plain = makeRealm(input);
    assert.equal(script.runInContext(plain,{timeout:1000}),undefined);
    const ctx = makeRealm(input);
    assert.notEqual(plain.Atomics,ctx.Atomics);
    const finish = instrument(ctx,op);
    assert.equal(script.runInContext(ctx,{timeout:1000}),undefined);
    const result = finish();
    visits += result.index;
    assertions += result.assertions;
    modes.push(mode);
  }
  console.log(JSON.stringify({hash:sha256(source),profile,modes,visits,assertions}));
}
