import assert from "node:assert/strict";
import { makeObserver } from "./try-flow.mjs";
import { shell } from "./sm-typed-shell.mjs";

const cases = new Map([
  ["test/staging/sm/TypedArray/sorting_buffer_access.js",{"sha256":"d51196bfc5c0a079824aa0fd558bac18ed27cdf689ade708147241d423cd1c83","kind":"poison","probes":10,"profile":"smTypedPoisonBuffer","calls":20}],
]);


// Read through the captured intrinsic getter to avoid shadowing the
// Script's experiment. Only explicitly invoke the poison after completion.
export const smTypedPoisonBuffer = makeObserver(cases,(ctx,{path},mode,spec) => {
  const { all,prototype } = shell(ctx,path);
  const slots = ["buffer","byteOffset","length","byteLength"].map(name =>
    Object.getOwnPropertyDescriptor(prototype,name).get);
  const blocks = new Set(), rows = new Map(), getters = new Set();
  let shared, pending, last, helpers = 0, calls = 0;
  function examine(view,ctor,block) {
    const [buf,start,count,bytes] = slots.map(read => Reflect.apply(read,view,[]));
    assert.equal(Object.getPrototypeOf(view),ctor.prototype,path);
    assert.equal(start,0,path);
    assert.equal(count,1024,path);
    assert.equal(bytes,1024 * ctor.BYTES_PER_ELEMENT,path);
    assert.equal(buf,block,path);
    assert.equal(Object.getPrototypeOf(buf),ctx.isSharedConstructor(ctor)
      ? ctx.SharedArrayBuffer.prototype : ctx.ArrayBuffer.prototype,path);
    assert.equal(buf.byteLength,bytes,path);
    for (let i=0;i<1024;i++) if (!Object.is(view[i],0)) assert.fail(path);
    for (const b of new ctx.Uint8Array(buf)) if (b !== 0) assert.fail(path);
  }
  function installed(view,get) {
    assert.deepEqual(Object.getOwnPropertyDescriptor(view,"buffer"),
      { get, set:undefined, configurable:false, enumerable:false },path);
  }
  ctx.assert.sameValue = new Proxy(ctx.assert.sameValue,{
    apply(fn,receiver,args) {
      assert.equal(calls,10 + helpers,path);
      assert.equal(pending,undefined,path);
      assert.equal(shared,undefined,path);
      assert.equal(args.length,2,path);
      assert.equal(args[0],args[1],path);
      assert.equal(Object.getPrototypeOf(args[0]),ctx.SharedArrayBuffer.prototype,path);
      shared = args[0];
      helpers++;
      return Reflect.apply(fn,receiver,args);
    }
  });
  ctx.Object.defineProperty = new Proxy(ctx.Object.defineProperty,{
    apply(fn,receiver,args) {
      const [view,name,d] = args;
      assert.equal(receiver,ctx.Object,path);
      assert.equal(args.length,3,path);
      assert.equal(pending,undefined,path);
      assert.equal(view,ctx.testArray,path);
      assert.equal(ctx.ctor,all[calls],path);
      assert.equal(name,"buffer",path);
      assert.equal(Object.hasOwn(view,name),false,path);
      assert.deepEqual(Reflect.ownKeys(d),["get"],path);
      assert.equal(typeof d.get,"function",path);
      assert.equal(d.get.name,"get",path);
      assert.equal(d.get.length,0,path);
      assert.equal(Object.hasOwn(d.get,"prototype"),false,path);
      const block = Reflect.apply(slots[0],view,[]);
      assert.equal(calls >= 10 ? block : undefined,shared,path);
      shared = undefined;
      examine(view,ctx.ctor,block);
      const output = Reflect.apply(fn,receiver,args);
      assert.equal(output,view,path);
      installed(view,d.get);
      rows.set(view,{ctor:ctx.ctor,block,get:d.get});
      blocks.add(block);
      getters.add(d.get);
      pending = view;
      return output;
    }
  });
  prototype.sort = new Proxy(prototype.sort,{
    apply(fn,view,args) {
      assert.equal(view,pending,path);
      assert.equal(view,ctx.testArray,path);
      assert.equal(args.length,0,path);
      const {ctor,block,get} = rows.get(view);
      assert.equal(ctor,all[calls],path);
      installed(view,get);
      examine(view,ctor,block);
      const output = Reflect.apply(fn,view,args);
      assert.equal(output,view,path);
      installed(view,get);
      examine(view,ctor,block);
      calls++;
      last = output;
      pending = undefined;
      return output;
    }
  });
  return output => {
    assert.equal(calls,spec.calls,path);
    assert.equal(helpers,spec.probes,path);
    assert.equal(rows.size,calls,path);
    assert.equal(blocks.size,calls,path);
    assert.equal(getters.size,calls,path);
    assert.equal(output,last,path);
    assert.equal(output,ctx.testArray,path);
    assert.equal(ctx.ctor,all.at(-1),path);
    assert.equal(pending,undefined,path);
    assert.equal(shared,undefined,path);
    const errors = new Set();
    for (const [view,{ctor,block,get}] of rows) {
      installed(view,get);
      assert.throws(() => Reflect.get(view,"buffer"),e => {
        assert.equal(Object.getPrototypeOf(e),ctx.Error.prototype,path);
        assert.equal(e.message,"FAIL: Buffer accessed directly",path);
        errors.add(e);
        return true;
      },path);
      examine(view,ctor,block);
    }
    assert.equal(errors.size,calls,path);
  };
});
