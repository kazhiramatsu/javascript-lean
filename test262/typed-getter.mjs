import assert from "node:assert/strict";
import { sha256 } from "./inventory.mjs";
import { factoryRoster } from "./typed-callback.mjs";

const helpers = new Map([
  ["assert.js","206e274ca325eb8a652e3911c3fbd090e2480d11ed7579dc17a5d17a2360ed48"],
  ["sta.js","1930c54af79455c484799f43e9a28e2b2f15c40d0917c9941ca54e26db243f35"],
  ["testTypedArray.js","5123918585ff2c0865126a811d92952fcf75c352fb9f94de2d16477f95c2b0d0"],
]);

const directory = /^test\/built-ins\/TypedArray\/prototype\/(buffer|byteLength|byteOffset|length|Symbol\.toStringTag)\/(BigInt\/)?([^/]+)\.js$/;

function scenario(path) {
  const [,field,family,stem] = directory.exec(path) ?? [];
  if (!field) return;
  const tag = field === "Symbol.toStringTag", big = !!family;
  const plain = !big && !tag && stem === "this-has-no-typedarrayname-internal";
  const inherited = !big && field === "buffer" && stem === "this-inherits-typedarray";
  if (!plain && !inherited && stem !== "return-" + (tag ? "typedarrayname" : field.toLowerCase())) return;
  const buffers = !plain && !inherited && (field === "buffer" || field === "byteOffset");
  return {path,field,big,tag,plain,inherited,buffers};
}

export const typedGetterProfile = path => scenario(path) ? "typedGetter" : undefined;

export function typedGetterMetadata(row,profile) {
  const info = scenario(row.path);
  assert.ok(info && profile === "typedGetter",row.path);
  const features = [...(info.big ? ["BigInt"] : []),...(info.plain ? ["DataView"] : []),
    ...(info.tag ? ["Symbol.toStringTag"] : []),"TypedArray"];
  assert.deepEqual([row.phase,row.type,row.flags,row.modes,row.features,row.includes,row.harness],
    ["positive",null,[],["sloppy","strict"],features,["testTypedArray.js"],Array.from(helpers.keys())],row.path);
}

export function typedGetterPlan(row,source,harness,profile) {
  typedGetterMetadata(row,profile);
  assert.equal(sha256(source),row.sha256,row.path);
  for (const name of row.harness) assert.equal(sha256(harness.get(name)),helpers.get(name),name);
  return ctx => observe(ctx,scenario(row.path));
}

function observe(ctx,{path,field,big,tag,plain,inherited,buffers}) {
  const proto = Object.getPrototypeOf(ctx.Uint8Array.prototype);
  const key = tag ? ctx.Symbol.toStringTag : field;
  const desc = Object.getOwnPropertyDescriptor(proto,key);
  assert.deepEqual([desc.set,desc.enumerable,desc.configurable],[undefined,false,true],path);
  const read = new Map(["length","buffer","byteOffset","byteLength"].map(k =>
    [k,Object.getOwnPropertyDescriptor(proto,k).get]));
  const slot = (a,k) => Reflect.apply(read.get(k),a,[]);
  const targets = [ctx.Object,ctx.Array,ctx.ArrayBuffer,ctx.DataView];
  const name = big ? "testWithBigIntTypedArrayConstructors" : "testWithTypedArrayConstructors";
  const roster = plain ? [] : factoryRoster(ctx,big).filter(x => !buffers || x.name.endsWith("ArrayBuffer"));
  const seen = new Set();
  let cursor = 0, calls = 0, making = false, selected, active = plain ? {stage:"next",i:0} : null;

  function reject(fn,self,args) {
    assert.equal(active.stage,"catch",path);
    if (inherited) {
      const parent = Object.getPrototypeOf(self);
      assert.equal(parent,active.parent,path);
      assert.equal(self,active.child,path);
      assert.equal(slot(parent,"length"),5,path);
      assert.equal(Object.getPrototypeOf(parent),active.ctor.prototype,path);
    } else {
      assert.equal(Object.getPrototypeOf(self),targets[active.i].prototype,path);
      if (active.i === 1) assert.ok(Array.isArray(self),path);
      if (active.i === 2) {
        assert.equal(self.byteLength,8,path);
        selected = self;
      }
      if (active.i === 3) {
        assert.equal(self.byteLength,8,path);
        assert.equal(self.byteOffset,0,path);
        assert.notEqual(self.buffer,selected,path);
      }
    }
    try { Reflect.apply(fn,self,args); }
    catch (error) {
      assert.equal(error.constructor,ctx.TypeError,path);
      active.stage = "thrown";
      throw error;
    }
    assert.fail(path);
  }

  Object.defineProperty(proto,key,{...desc,get:new Proxy(desc.get,{
    apply(fn,self,args) {
      // The harness may read a scratch .buffer while preparing an argument.
      if (making) return Reflect.apply(fn,self,args);
      assert.equal(args.length,0,path);
      assert.ok(!seen.has(self),path);
      seen.add(self);
      if (plain || inherited) return reject(fn,self,args);
      assert.equal(active.stage,"next",path);
      const [count,len,offset,want] = active.plan[active.i];
      assert.equal(active.created.length,count,path);
      assert.equal(Object.getPrototypeOf(self),active.ctor.prototype,path);
      assert.equal(slot(self,"length"),len,path);
      assert.equal(slot(self,"byteOffset"),offset,path);
      const buffer = slot(self,"buffer");
      if (buffers && count === 1) assert.equal(buffer,active.created[0],path);
      if (count === 2) assert.ok(!active.created.includes(buffer),path);
      active.value = want === null ? buffer : want;
      const answer = Reflect.apply(fn,self,args);
      assert.equal(answer,active.value,path);
      active.stage = "result";
      return answer;
    }
  })});

  if (plain || inherited) ctx.assert.throws = new Proxy(ctx.assert.throws,{
    apply(fn,self,args) {
      assert.equal(active.stage,"next",path);
      assert.equal(args[0],ctx.TypeError,path);
      active.stage = "catch";
      const answer = Reflect.apply(fn,self,args);
      assert.equal(active.stage,"thrown",path);
      active.i++;
      active.stage = "next";
      return answer;
    }
  });
  else ctx.assert.sameValue = new Proxy(ctx.assert.sameValue,{
    apply(fn,self,args) {
      assert.equal(active.stage,"result",path);
      assert.equal(args[0],active.value,path);
      assert.equal(args[1],active.value,path);
      active.i++;
      active.stage = "next";
      return Reflect.apply(fn,self,args);
    }
  });
  if (inherited) ctx.Object.setPrototypeOf = new Proxy(ctx.Object.setPrototypeOf,{
    apply(fn,self,args) {
      assert.equal(active.stage,"next",path);
      assert.equal(active.created.length,1,path);
      assert.equal(active.child,undefined,path);
      [active.child,active.parent] = args;
      assert.equal(Object.getPrototypeOf(active.child),ctx.Object.prototype,path);
      const result = Reflect.apply(fn,self,args);
      assert.equal(result,active.child,path);
      return result;
    }
  });
  if (!plain) ctx[name] = new Proxy(ctx[name],{
    apply(fn,self,args) {
      assert.equal(calls++,0,path);
      assert.equal(args.length,buffers ? 3 : 1,path);
      if (buffers) {
        assert.equal(args[1],null,path);
        assert.deepEqual(Array.from(args[2]),["arraybuffer"],path);
      }
      args[0] = new Proxy(args[0],{
        apply(body,receiver,pair) {
          const [ctor,factory] = pair, row = roster[cursor++];
          assert.equal(pair.length,2,path);
          assert.equal(ctor,row.ctor,path);
          assert.equal(factory.name,row.name,path);
          const width = ctor.BYTES_PER_ELEMENT;
          const offset = field === "byteOffset";
          const n = tag ? 0 : inherited ? 5 : offset ? 8 : buffers ? 1 : 42;
          // Each row records preceding factory calls, length, offset, and expected getter value.
          const plan = tag ? [[1,0,0,ctor.name]] : offset ? [[0,0,0,0],[1,4,4*width,4*width],[2,4,0,0]] :
            buffers ? [[1,1,0,null]] : [[0,0,0,0],[1,42,0,field === "length" ? 42 : 42*width]];
          active = {ctor,plan,i:0,created:[],stage:"next"};
          const make = new Proxy(factory,{
            apply(target,that,input) {
              assert.equal(active.stage,"next",path);
              assert.equal(active.i,active.created.length + (buffers && !offset || tag || inherited ? 0 : 1),path);
              assert.deepEqual(Array.from(input),[n],path);
              making = true;
              let v;
              try { v = Reflect.apply(target,that,input); }
              finally { making = false; }
              if (buffers) {
                assert.equal(Object.getPrototypeOf(v),ctx.ArrayBuffer.prototype,path);
                assert.equal(v.byteLength,n*width,path);
                assert.ok(!active.created.includes(v),path);
              }
              active.created.push(v);
              return v;
            }
          });
          const value = Reflect.apply(body,receiver,[ctor,make]);
          assert.equal(active.stage,"next",path);
          assert.equal(active.created.length,offset ? 2 : 1,path);
          assert.equal(active.i,inherited ? 1 : plan.length,path);
          active = null;
          return value;
        }
      });
      return Reflect.apply(fn,self,args);
    }
  });
  return completion => {
    assert.equal(completion,undefined,path);
    assert.deepEqual([calls,cursor],[plain ? 0 : 1,roster.length],path);
    if (plain) assert.deepEqual([active.i,active.stage],[4,"next"],path);
  };
}
