import assert from "node:assert/strict";
import { sha256 } from "./inventory.mjs";

const helpers = new Map([
  ["assert.js","206e274ca325eb8a652e3911c3fbd090e2480d11ed7579dc17a5d17a2360ed48"],
  ["sta.js","1930c54af79455c484799f43e9a28e2b2f15c40d0917c9941ca54e26db243f35"],
  ["detachArrayBuffer.js","d487a9c3c7d51b7e9d66c5fce89929ab3d09a6341d21a833e38f9caba6bf2e0e"],
]);

const root = "test/built-ins/TypedArray/";
const from = /^from\/from-(array|typedarray|typedarray-into-itself)-mapper-(detaches-result|makes-result-out-of-bounds)\.js$/;

function script(path) {
  if (path === root + "from/iterated-array-changed-by-tonumber.js") {
    return {profile:"typedFromTruncate",includes:[],features:["TypedArray"]};
  }
  if (path === root + "of/resized-with-out-of-bounds-and-in-bounds-indices.js") {
    return {profile:"typedOfEdit",includes:[],features:["TypedArray","resizable-arraybuffer"]};
  }
  if (!path.startsWith(root)) return;
  const hit = from.exec(path.slice(root.length));
  if (!hit) return;
  const detach = hit[2] === "detaches-result";
  const profile = detach ? "typedFromDetach" : "typedFromShrink";
  const includes = detach ? ["detachArrayBuffer.js"] : [];
  const features = detach ? ["TypedArray"] : ["TypedArray","resizable-arraybuffer"];
  return {profile,includes,features,detach,array:hit[1] === "array",alias:hit[1] === "typedarray-into-itself"};
}

export function typedStaticEditProfile(path) {
  return script(path)?.profile;
}

export function typedStaticEditMetadata(row,profile) {
  const spec = script(row.path);
  assert.ok(spec && spec.profile === profile,row.path);
  const {features,includes} = spec;
  assert.deepEqual([row.phase,row.type,row.flags,row.modes,row.features,row.includes,row.harness],
    ["positive",null,[],["sloppy","strict"],features,includes,["assert.js","sta.js",...includes]],row.path);
}

export function typedStaticEditPlan(row,source,harness,profile) {
  typedStaticEditMetadata(row,profile);
  assert.equal(sha256(source),row.sha256,row.path);
  for (const name of row.harness) assert.equal(sha256(harness.get(name)),helpers.get(name),name);
  const spec = script(row.path);
  if (profile === "typedFromTruncate") return ctx => truncate(ctx,row.path);
  if (profile === "typedOfEdit") return ctx => ofItems(ctx,row.path);
  return ctx => mapped(ctx,row.path,spec);
}

// Only the second realm has a temporary retrieval point on this input.
// Keep both original receiver objects. The iterator is fully consumed
// before invoking the constructor, including when it aliases the target.
function watchSource(ctx,path,input,next,values) {
  const key = ctx.Symbol.iterator;
  assert.equal(Object.hasOwn(input,key),false,path);
  const native = input[key];
  const method = new Proxy(native,{
    apply(fn,self,args) {
      next("iterator");
      assert.equal(self,input,path);
      assert.equal(args.length,0,path);
      const it = Reflect.apply(fn,self,args);
      const originalNext = it.next;
      let i = 0;
      Object.defineProperty(it,"next",{configurable:true,value:new Proxy(originalNext,{
        apply(fn,receiver,args) {
          const done = i === values.length;
          next(done ? "done" : "item");
          assert.equal(receiver,it,path);
          assert.equal(args.length,0,path);
          const r = Reflect.apply(fn,receiver,args);
          assert.equal(r.done,done,path);
          assert.equal(r.value,done ? undefined : values[i],path);
          ++i;
          return r;
        },
      })});
      return it;
    },
  });
  Object.defineProperty(input,key,{configurable:true,get() {
    next("method");
    assert.equal(this,input,path);
    return method;
  }});
  return () => { assert.equal(Reflect.deleteProperty(input,key),true,path); };
}

function mapped(ctx,path,{detach,array,alias}) {
  const C = ctx.Int8Array, shared = Object.getPrototypeOf(C.prototype);
  const Static = Object.getPrototypeOf(ctx.Int32Array);
  assert.equal(Object.getPrototypeOf(C),Static,path);
  const actions = [
    ...(alias ? ["set"] : []),"from","method","iterator","item","item","item","done",
    "constructor","map","map","cut","map","return","identity","length",...(detach ? [] : ["first"]),
  ];
  let cursor = 0, seeded, target, buffer, input, returned;
  let mapping = false, edited = false;
  function next(key) {
    assert.equal(key,actions[cursor++],path);
  }
  function original(self) {
    assert.equal(Object.getPrototypeOf(self),array ? ctx.Array.prototype : C.prototype,path);
    assert.equal(self.length,3,path);
    assert.deepEqual([self[0],self[1],self[2]],[0,1,2],path);
  }
  function destination(progress) {
    assert.equal(Object.getPrototypeOf(target),C.prototype,path);
    assert.equal(target.buffer,buffer,path);
    assert.equal(buffer.detached,edited && detach,path);
    const n = edited ? (detach ? 0 : 1) : 3;
    assert.equal(target.length,n,path);
    assert.equal(buffer.byteLength,n,path);
    for (let i=0;i<3;i++) {
      const expected = i === 0 && progress ? 10 : alias ? i : 0;
      assert.equal(target[i],i < n ? expected : undefined,path);
      assert.equal(i in target,i < n,path);
    }
    if (!alias) original(input);
  }
  shared.set = new Proxy(shared.set,{
    apply(fn,self,args) {
      next("set");
      assert.equal(Object.getPrototypeOf(self),C.prototype,path);
      assert.equal(args.length,1,path);
      assert.equal(Object.getPrototypeOf(args[0]),ctx.Array.prototype,path);
      assert.deepEqual(Array.from(args[0]),[0,1,2],path);
      assert.deepEqual([self[0],self[1],self[2]],[0,0,0],path);
      const result = Reflect.apply(fn,self,args);
      assert.equal(result,undefined,path);
      original(self);
      seeded = self;
      return result;
    },
  });
  const host = detach ? ctx : ctx.ArrayBuffer.prototype;
  const action = detach ? "$DETACHBUFFER" : "resize";
  host[action] = new Proxy(host[action],{
    apply(fn,self,args) {
      next("cut");
      assert.ok(mapping && !edited,path);
      assert.equal(args.length,1,path);
      assert.equal(detach ? args[0] : self,buffer,path);
      if (!detach) assert.equal(args[0],1,path);
      destination(true);
      const result = Reflect.apply(fn,self,args);
      assert.equal(result,undefined,path);
      edited = true;
      destination(true);
      return result;
    },
  });

  Static.from = new Proxy(Static.from,{
    apply(fn,self,args) {
      next("from");
      assert.equal(args.length,2,path);
      input = args[0];
      original(input);
      if (alias) assert.equal(input,seeded,path);
      const ctor = new Proxy(self,{
        construct(base,args,newTarget) {
          next("constructor");
          assert.equal(newTarget,ctor,path);
          assert.deepEqual(Array.from(args),[3],path);
          target = Reflect.construct(base,args,base);
          buffer = target.buffer;
          assert.equal(buffer.resizable,!detach,path);
          assert.equal(buffer.maxByteLength,detach ? 3 : 5,path);
          assert.equal(target === input,alias,path);
          if (!array) assert.equal(input.buffer === buffer,alias,path);
          destination(false);
          return target;
        },
      });
      let k = 0;
      const callback = new Proxy(args[1],{
        apply(map,thisArg,args) {
          next("map");
          assert.equal(thisArg,undefined,path);
          assert.deepEqual(Array.from(args),[k,k],path);
          assert.equal(edited,k === 2,path);
          destination(k > 0);
          mapping = true;
          let result;
          try {
            result = Reflect.apply(map,thisArg,args);
          } finally {
            mapping = false;
          }
          assert.equal(result,10+k,path);
          assert.equal(edited,k > 0,path);
          destination(k > 0);
          ++k;
          return result;
        },
      });
      const restore = watchSource(ctx,path,input,next,[0,1,2]);
      try {
        returned = Reflect.apply(fn,ctor,[input,callback]);
      } finally {
        restore();
      }
      next("return");
      assert.equal(k,3,path);
      assert.equal(returned,target,path);
      destination(true);
      return returned;
    },
  });
  let count = 0;
  ctx.assert.sameValue = new Proxy(ctx.assert.sameValue,{
    apply(fn,self,args) {
      next(["identity","length","first"][count]);
      const value = [target,detach ? 0 : 1,10][count++];
      assert.equal(args.length,2,path);
      assert.equal(args[0],value,path);
      assert.equal(args[1],value,path);
      return Reflect.apply(fn,self,args);
    },
  });
  return completion => {
    assert.equal(completion,undefined,path);
    assert.equal(cursor,actions.length,path);
    assert.equal(returned,target,path);
    assert.equal(edited,true,path);
    destination(true);
  };
}


function ofItems(ctx,path) {
  const C = ctx.Int8Array, Static = Object.getPrototypeOf(C);
  const actions = [
    "check","check","check","check","of","construct","first","shrink","second","grow","result",
    "check","check","check","check","check","check",
  ];
  let cursor = 0, checked = 0, target, buffer, returned;
  let converting = -1;
  function next(key) {
    assert.equal(key,actions[cursor++],path);
  }
  function view(expected) {
    assert.equal(Object.getPrototypeOf(target),C.prototype,path);
    assert.equal(target.buffer,buffer,path);
    assert.equal(buffer.resizable,true,path);
    assert.equal(buffer.detached,false,path);
    assert.equal(buffer.maxByteLength,4,path);
    assert.equal(buffer.byteLength,expected.length,path);
    assert.equal(target.length,expected.length,path);
    for (let i=0;i<=4;i++) {
      assert.equal(i in target,i < expected.length,path);
      assert.equal(target[i],expected[i],path);
    }
  }
  function coercion(value,index) {
    assert.equal(Object.getPrototypeOf(value),ctx.Object.prototype,path);
    assert.deepEqual(Reflect.ownKeys(value),["valueOf"],path);
    value.valueOf = new Proxy(value.valueOf,{
      apply(fn,self,args) {
        next(index === 0 ? "first" : "second");
        assert.equal(self,value,path);
        assert.equal(args.length,0,path);
        assert.equal(converting,-1,path);
        view(index === 0 ? [0,0,0] : []);
        converting = index;
        const result = Reflect.apply(fn,self,args);
        converting = -1;
        assert.equal(result,index+1,path);
        view(index === 0 ? [] : [0,0,0,0]);
        return result;
      },
    });
  }
  const proto = ctx.ArrayBuffer.prototype;
  proto.resize = new Proxy(proto.resize,{
    apply(fn,self,args) {
      next(converting === 0 ? "shrink" : "grow");
      assert.ok(converting === 0 || converting === 1,path);
      assert.equal(self,buffer,path);
      assert.deepEqual(Array.from(args),[converting === 0 ? 0 : 4],path);
      const result = Reflect.apply(fn,self,args);
      assert.equal(result,undefined,path);
      view(converting === 0 ? [] : [0,0,0,0]);
      return result;
    },
  });
  Static.of = new Proxy(Static.of,{
    apply(fn,self,args) {
      next("of");
      assert.equal(typeof self,"function",path);
      assert.equal(args.length,3,path);
      assert.equal(args[2],3,path);
      assert.notEqual(args[0],args[1],path);
      coercion(args[0],0);
      coercion(args[1],1);
      const ctor = new Proxy(self,{
        construct(original,items,newTarget) {
          next("construct");
          assert.equal(newTarget,ctor,path);
          assert.deepEqual(Array.from(items),[3],path);
          target = Reflect.construct(original,items,original);
          buffer = target.buffer;
          view([0,0,0]);
          return target;
        },
      });
      returned = Reflect.apply(fn,ctor,args);
      next("result");
      assert.equal(returned,target,path);
      view([0,2,3,0]);
      return returned;
    },
  });
  ctx.assert.sameValue = new Proxy(ctx.assert.sameValue,{
    apply(fn,self,args) {
      next("check");
      const value = [3,0,0,0,target,4,0,2,3,0][checked++];
      assert.equal(args.length,2,path);
      assert.equal(args[0],value,path);
      assert.equal(args[1],value,path);
      return Reflect.apply(fn,self,args);
    },
  });
  return completion => {
    assert.equal(completion,undefined,path);
    assert.equal(cursor,actions.length,path);
    assert.equal(checked,10,path);
    assert.equal(returned,target,path);
    view([0,2,3,0]);
  };
}

function truncate(ctx,path) {
  const C = ctx.Int32Array, Static = Object.getPrototypeOf(C);
  const actions = [
    "from","method","iterator","item","item","item","done",
    "constructor","valueOf","return","check","check","check","check",
  ];
  let cursor = 0, checks = 0, input, target, returned;
  function next(op) {
    assert.equal(op,actions[cursor++],path);
  }
  function empty() {
    assert.equal(input.length,0,path);
    for (let k=0;k<3;k++) assert.equal(k in input,false,path);
  }
  function cells(expected) {
    assert.equal(Object.getPrototypeOf(target),C.prototype,path);
    assert.equal(target.length,3,path);
    assert.equal(target.byteLength,12,path);
    assert.equal(target.buffer.resizable,false,path);
    assert.deepEqual([target[0],target[1],target[2]],expected,path);
  }
  Static.from = new Proxy(Static.from,{
    apply(fn,self,args) {
      next("from");
      assert.equal(self,C,path);
      assert.equal(args.length,1,path);
      input = args[0];
      assert.equal(Object.getPrototypeOf(input),ctx.Array.prototype,path);
      assert.equal(input.length,3,path);
      const item = input[1];
      assert.equal(Object.getPrototypeOf(item),ctx.Object.prototype,path);
      assert.deepEqual(Reflect.ownKeys(item),["valueOf"],path);
      const values = [0,item,2];
      function original() {
        assert.equal(input.length,3,path);
        for (let i=0;i<3;i++) assert.equal(input[i],values[i],path);
      }
      original();
      const restore = watchSource(ctx,path,input,next,values);
      const ctor = new Proxy(self,{
        construct(base,args,newTarget) {
          next("constructor");
          assert.equal(newTarget,ctor,path);
          assert.deepEqual(Array.from(args),[3],path);
          original();
          target = Reflect.construct(base,args,base);
          cells([0,0,0]);
          return target;
        },
      });
      item.valueOf = new Proxy(item.valueOf,{
        apply(fn,receiver,args) {
          next("valueOf");
          assert.equal(receiver,item,path);
          assert.equal(args.length,0,path);
          original();
          cells([0,0,0]);
          const value = Reflect.apply(fn,receiver,args);
          assert.equal(value,100,path);
          empty();
          cells([0,0,0]);
          return value;
        },
      });
      try {
        returned = Reflect.apply(fn,ctor,args);
      } finally {
        restore();
      }
      next("return");
      assert.equal(target,returned,path);
      empty();
      cells([0,100,2]);
      return returned;
    },
  });
  ctx.assert.sameValue = new Proxy(ctx.assert.sameValue,{
    apply(fn,self,args) {
      next("check");
      const value = [3,0,100,2][checks++];
      assert.equal(args.length,2,path);
      assert.equal(args[0],value,path);
      assert.equal(args[1],value,path);
      return Reflect.apply(fn,self,args);
    },
  });
  return completion => {
    assert.equal(completion,undefined,path);
    assert.equal(cursor,actions.length,path);
    assert.equal(target,returned,path);
    empty();
    cells([0,100,2]);
  };
}
