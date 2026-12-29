import assert from "node:assert/strict";
import { Script } from "node:vm";
import { scriptContext } from "./realm.mjs";
import { sha256 } from "./inventory.mjs";
import { constructors, verifyResizeHelpers } from "./for-of-resize.mjs";

const prefix = "test/built-ins/TypedArray/prototype/toLocaleString/";
const ordinary = prefix + "resizable-buffer.js";
const grow = prefix + "user-provided-tolocalestring-grow.js";
const shrink = prefix + "user-provided-tolocalestring-shrink.js";
const array = "test/built-ins/Array/prototype/toLocaleString/";
const borrowedHashes = new Map([
  [array+"resizable-buffer.js","0ab2ab5dd1a500fd11254e72ea77b14c2bd8971a52fd1bcb25730530c1cd12d3"],
  [array+"user-provided-tolocalestring-grow.js","f1e230eab2c1268e58e880c513c262b5b245c3266eac6ccaebc2c8a3000022c5"],
  [array+"user-provided-tolocalestring-shrink.js","796db74e847333ca59642f720d0dbf58e8a9d937665762ee506b644a641afc8f"],
]);
const variant = path => borrowedHashes.has(path) ? prefix+path.slice(array.length) : path;
const hashes = new Map([
  [ordinary,"75dfe663e4db48a8a014d98960e2b890a3b47fa62fd71dd2644102a88a7ea5f1"],
  [grow,"206f6718f5ae54e331acaa5c364326915c2ef2741b041805e22a7e8abe23724f"],
  [shrink,"428e04f4f8c79887c0a4ef57df02326c13f1b7e1f97eb083d5fa34bcfbc7c2a6"],
]);

export const arrayLocaleResizePaths = Array.from(borrowedHashes.keys());
export const typedLocaleResizePaths = Array.from(hashes.keys());
export function typedLocaleResizeProfile(path) {
  if (hashes.has(path)) return "typedLocaleResize";
  if (borrowedHashes.has(path)) return "arrayLocaleResize";
}
export function validateTypedLocaleResize(row,profile) {
  const {path} = row;
  assert.ok(profile === "typedLocaleResize" || profile === "arrayLocaleResize",path);
  assert.equal(profile,typedLocaleResizeProfile(path),path);
  assert.equal(row.sha256,hashes.get(path) ?? borrowedHashes.get(path),path);
  const includes = ["resizableArrayBufferUtils.js"];
  assert.deepEqual([row.phase,row.type,row.modes,row.flags,row.features,row.includes,row.harness],
    ["positive",null,["sloppy","strict"],[],["resizable-arraybuffer"],includes,
      ["assert.js","sta.js",...includes]],path);
}

const big = C => C.name.includes("Big");
const value = (C,n) => big(C) ? BigInt(n) : n;
const zeros = n => Array(n).fill(0);

function *setup(C,kind) {
  yield {op:"create",C};
  const tails = kind === "fixed" ? [[0,4]] : kind === "tracking" ? [[]] :
    [[0,4],[2*C.BYTES_PER_ELEMENT,2],[0],[2*C.BYTES_PER_ELEMENT],[]];
  for (const [id,tail] of tails.entries()) yield {op:"construct",id,tail};
}

function *runOrdinary(C,borrowed) {
  yield* setup(C);
  let cells = zeros(4);
  for (const [n,ids] of [[4,[0,1,2,3]],[3,[0,1,2,3]],[1,[0,1,3,2]],[0,[0,1,3,2]],[6,[0,1,2,3]]]) {
    if (cells.length !== n) {
      const after = Array.from({length:n},(_,i) => cells[i] ?? 0);
      yield {op:"resize",cells,after};
      cells = after;
    }
    if (n >= 4) for (let i=0;i<n;++i) {
      yield {op:"write",cells,n:i*2};
      cells = cells.slice();
      cells[i] = i*2;
    }
    for (const id of ids) {
      const offset = 2*(id%2);
      const invalid = n < (id < 2 ? 4 : offset);
      const xs = invalid ? [] : cells.slice(offset,id < 2 ? 4 : n);
      if (invalid && !borrowed) yield {op:"throws"};
      yield {op:"typed",id,cells,xs,invalid,offset:invalid ? 0 : offset};
      if (borrowed) yield {op:"length",count:xs.length};
      else if (invalid) continue;
      for (const x of xs) yield {op:"native",x};
      yield {op:"separator"};
      if (borrowed) yield {op:"join",xs};
      yield {op:"compare",xs};
    }
  }
}

function *runOverride(C,kind,n,borrowed) {
  yield* setup(C,kind);
  yield {op:"install",big:false};
  yield {op:"install",big:true};
  const cells = zeros(4);
  const xs = n === 2 ? [0,0,"",""] : cells;
  yield {op:"typed",id:0,offset:0,cells,xs:cells,invalid:false};
  if (borrowed) yield {op:"length",count:4};
  for (let i=0;i<Math.min(n,4);++i) {
    yield {op:"user",x:0};
    if (i === 1) yield {op:"resize",cells,after:zeros(n)};
    yield {op:"native",x:0};
  }
  yield {op:"separator"};
  yield {op:"compare",xs};
}

function *history(path,roster,borrowed) {
  if (path === ordinary) {
    for (const C of roster) yield* runOrdinary(C,borrowed);
  } else {
    for (const kind of ["fixed","tracking"]) for (const C of roster)
      yield* runOverride(C,kind,path === shrink ? 2 : 6,borrowed);
    yield {op:"restore",big:false};
    yield {op:"restore",big:true};
  }
}

function wrap(proto,key,apply) { proto[key] = new Proxy(proto[key],{apply}); }

function observe(ctx,path,mode) {
  const entries = new Script("ctors").runInContext(ctx,{timeout:1000});
  const roster = constructors(ctx,path);
  const borrowed = borrowedHashes.has(path);
  const kind = variant(path);
  const events = history(kind,roster,borrowed);
  const custom = kind !== ordinary;
  const sep = new Script("['',''].toLocaleString()").runInContext(ctx,{timeout:1000});
  assert.equal(typeof sep,"string",path);
  assert.ok(sep.length <= 128,path);
  for (const proto of [ctx.Number.prototype,ctx.BigInt.prototype]) {
    for (let n=0;n<=10;++n) {
      const x = proto === ctx.Number.prototype ? n : BigInt(n);
      for (const args of [[],[undefined,undefined]])
        assert.equal(Reflect.apply(proto.toLocaleString,x,args),String(n),path);
    }
  }
  const blocks = new Set(), boxes = new Set(), users = new Set();
  let state,expecting = false,errors = 0,actual;
  // MayNeedBigInt makes its own assert.sameValue call before a write.
  // Keep its single type check distinct from the test's string assertions.
  let checkingNumber = false;
  function next(op) {
    const event = events.next().value;
    assert.equal(event?.op,op,path);
    return event;
  }
  function image(cells) {
    const {C,buffer,width} = state;
    assert.equal(buffer.byteLength,cells.length*width,path);
    const view = new C(buffer);
    assert.deepEqual(Array.from(view),cells.map(n => value(C,n)),path);
  }
  function forwarding(args) {
    if (args.length) assert.deepEqual(Array.from(args),[undefined,undefined],path);
  }
  for (const [index,C] of roster.entries()) entries[index] = new Proxy(C,{
    construct(target,args,receiver) {
      const {id,tail} = next("construct");
      assert.equal(C,state.C,path);
      assert.equal(target,C,path);
      assert.equal(receiver,entries[index],path);
      assert.equal(args[0],state.buffer,path);
      assert.deepEqual(Array.from(args).slice(1),tail,path);
      const x = Reflect.construct(C,args,C);
      assert.equal(Object.getPrototypeOf(x),C.prototype,path);
      assert.equal(x.buffer,state.buffer,path);
      assert.ok(!state.views.includes(x),path);
      state.views[id] = x;
      return x;
    }
  });
  wrap(ctx,"CreateResizableArrayBuffer",(fn,self,args) => {
    const {C} = next("create");
    const width = C.BYTES_PER_ELEMENT;
    assert.deepEqual(Array.from(args),[4*width,8*width],path);
    const buffer = Reflect.apply(fn,self,args);
    assert.ok(!blocks.has(buffer),path);
    blocks.add(buffer);
    assert.equal(Object.getPrototypeOf(buffer),ctx.ArrayBuffer.prototype,path);
    assert.equal(buffer.resizable,true,path);
    assert.equal(buffer.maxByteLength,8*width,path);
    state = {C,width,buffer,views:[]};
    image(zeros(4));
    return buffer;
  });
  wrap(ctx,"MayNeedBigInt",(fn,self,args) => {
    const {cells,n} = next("write");
    image(cells);
    assert.equal(args.length,2,path);
    assert.equal(args[0],state.views[4],path);
    assert.equal(args[1],n,path);
    assert.equal(checkingNumber,false,path);
    checkingNumber = true;
    const cast = Reflect.apply(fn,self,args);
    assert.equal(checkingNumber,false,path);
    assert.equal(cast,value(state.C,n),path);
    return cast;
  });
  wrap(ctx.ArrayBuffer.prototype,"resize",(fn,self,args) => {
    const {cells,after} = next("resize");
    image(cells);
    assert.equal(self,state.buffer,path);
    assert.deepEqual(Array.from(args),[after.length*state.width],path);
    const result = Reflect.apply(fn,self,args);
    assert.equal(result,undefined,path);
    image(after);
    return result;
  });

  function install(proto,isBig) {
    const native = new Proxy(proto.toLocaleString,{
      apply(fn,self,args) {
        const {x} = next("native");
        assert.equal(isBig,big(state.C),path);
        if (custom) assert.equal(args.length,0,path);
        else forwarding(args);
        if (custom && mode === "sloppy") {
          assert.equal(typeof self,"object",path);
          assert.equal(Object.getPrototypeOf(self),proto,path);
          assert.ok(!boxes.has(self),path);
          boxes.add(self);
          assert.equal(Reflect.apply(proto.valueOf,self,[]),value(state.C,x),path);
        } else assert.equal(self,value(state.C,x),path);
        const result = Reflect.apply(fn,self,args);
        assert.equal(result,String(x),path);
        return result;
      }
    });
    let held = native;
    Object.defineProperty(proto,"toLocaleString",{
      configurable:true,
      get() { return held; },
      set(fn) {
        assert.equal(this,proto,path);
        if (fn === native) {
          assert.equal(next("restore").big,isBig,path);
          held = native;
          return;
        }
        assert.equal(next("install").big,isBig,path);
        assert.equal(Object.getPrototypeOf(fn),ctx.Function.prototype,path);
        assert.ok(!users.has(fn),path);
        users.add(fn);
        held = new Proxy(fn,{
          apply(method,self,args) {
            const {x} = next("user");
            assert.equal(isBig,big(state.C),path);
            assert.equal(self,value(state.C,x),path);
            forwarding(args);
            const result = Reflect.apply(method,self,args);
            assert.equal(result,String(x),path);
            return result;
          }
        });
      },
    });
    return native;
  }
  const numeric = install(ctx.Number.prototype,false);
  const bigint = install(ctx.BigInt.prototype,true);
  wrap(ctx.assert,"throws",(fn,self,args) => {
    next("throws");
    assert.equal(args.length,2,path);
    assert.equal(args[0],ctx.TypeError,path);
    assert.equal(expecting,false,path);
    expecting = true;
    const old = errors;
    const result = Reflect.apply(fn,self,args);
    assert.equal(errors,old+1,path);
    expecting = false;
    return result;
  });
  const shared = Object.getPrototypeOf(ctx.Uint8Array.prototype);
  let pending;
  if (borrowed) {
    const getter = Object.getOwnPropertyDescriptor(shared,"length").get;
    Object.defineProperty(shared,"length",{
      get: new Proxy(getter,{
        apply(fn,self,args) {
          const out = Reflect.apply(fn,self,args);
          if (pending !== undefined) {
            assert.equal(self,pending,path);
            assert.equal(args.length,0,path);
            assert.equal(out,next("length").count,path);
            pending = undefined;
          }
          return out;
        }
      })
    });
    if (!custom) wrap(ctx.Array.prototype,"join",(fn,self,args) => {
      const {xs} = next("join");
      assert.equal(Object.getPrototypeOf(self),ctx.Array.prototype,path);
      assert.deepEqual(Array.from(self),xs,path);
      assert.deepEqual(Array.from(args),[sep],path);
      const result = Reflect.apply(fn,self,args);
      assert.equal(result,xs.join(sep),path);
      return result;
    });
  }
  function invoke(fn,self,args) {
    const {id,cells,xs,invalid,offset} = next("typed");
    assert.equal(self,state.views[id],path);
    assert.equal(expecting,invalid && !borrowed,path);
    assert.equal(self.byteOffset,offset*state.width,path);
    assert.equal(args.length,0,path);
    image(cells);
    assert.equal(self.length,xs.length,path);
    for (let i=0;i<xs.length;++i) assert.equal(self[i],value(state.C,xs[i]),path);
    try {
      if (borrowed) pending = self;
      actual = Reflect.apply(fn,self,args);
      assert.equal(pending,undefined,path);
      assert.ok(!invalid || borrowed,path);
      const pieces = custom && kind === shrink ? [0,0,"",""] : xs;
      assert.equal(actual,pieces.join(sep),path);
      return actual;
    } catch (error) {
      assert.ok(!borrowed && invalid && error.constructor === ctx.TypeError,path);
      ++errors;
      throw error;
    }
  }
  if (!borrowed) wrap(shared,"toLocaleString",invoke);
  wrap(ctx.Array.prototype,"toLocaleString",(fn,self,args) => {
    if (borrowed && !Array.isArray(self)) return invoke(fn,self,args);
    next("separator");
    assert.equal(Object.getPrototypeOf(self),ctx.Array.prototype,path);
    assert.equal(args.length,0,path);
    assert.deepEqual(Array.from(self),["",""],path);
    const result = Reflect.apply(fn,self,args);
    assert.equal(result,sep,path);
    return result;
  });
  wrap(ctx.assert,"sameValue",(fn,self,args) => {
    if (checkingNumber) {
      assert.equal(self,ctx.assert,path);
      assert.deepEqual(Array.from(args),["number","number"],path);
      checkingNumber = false;
      return Reflect.apply(fn,self,args);
    }
    const {xs} = next("compare");
    assert.equal(args.length,2,path);
    assert.equal(args[0],actual,path);
    assert.equal(args[1],xs.join(sep),path);
    return Reflect.apply(fn,self,args);
  });
  return completion => {
    assert.equal(completion,custom ? bigint : undefined,path);
    assert.equal(ctx.Number.prototype.toLocaleString,numeric,path);
    assert.equal(ctx.BigInt.prototype.toLocaleString,bigint,path);
    assert.equal(expecting,false,path);
    assert.ok(events.next().done,path);
    assert.equal(errors,custom || borrowed ? 0 : 8*roster.length,path);
    assert.equal(pending,undefined,path);
    assert.equal(blocks.size,(custom ? 2 : 1)*roster.length,path);
    assert.equal(users.size,custom ? 4*roster.length : 0,path);
    const expectedBoxes = kind === grow ? 8 : 4;
    assert.equal(boxes.size,custom && mode === "sloppy" ? expectedBoxes*roster.length : 0,path);
  };
}

function fresh(row,harness) {
  const ctx = scriptContext();
  for (const name of row.harness)
    new Script(harness.get(name),{filename:name}).runInContext(ctx,{timeout:1000});
  return ctx;
}

export function observeTypedLocaleResize({row,source,profile},harness) {
  validateTypedLocaleResize(row,profile);
  assert.equal(sha256(source),row.sha256,row.path);
  verifyResizeHelpers(row,harness,false);
  for (const mode of row.modes) {
    const raw = (mode === "strict" ? '"use strict";\n' : "") + source;
    const script = new Script(raw,{filename:row.path});
    const run = ctx => script.runInContext(ctx,{timeout:1000});
    const direct = fresh(row,harness);
    const number = direct.Number.prototype.toLocaleString;
    const bigInt = direct.BigInt.prototype.toLocaleString;
    assert.equal(run(direct),variant(row.path) === ordinary ? undefined : bigInt,row.path);
    assert.equal(direct.Number.prototype.toLocaleString,number,row.path);
    assert.equal(direct.BigInt.prototype.toLocaleString,bigInt,row.path);
    const ctx = fresh(row,harness);
    const check = observe(ctx,row.path,mode);
    check(run(ctx));
  }
  return row.modes.length;
}
