import assert from "node:assert/strict";
import { makeObserver, sameChecks } from "./try-flow.mjs";
import { shell } from "./sm-typed-shell.mjs";
import { typedSlots } from "./sm-typed-set.mjs";

const cases = new Map([
  ["test/staging/sm/TypedArray/constructor-ArrayBuffer-species.js",{"sha256":"efd3c0759523a22d0e928770ba97df16c3e95650a32855bfe4fa77c09649bfe4","kind":"species","probes":200,"profile":"smTypedClone"}],
]);

const bytesOf = buffer => [...new Uint8Array(buffer)];

export const smTypedClone = makeObserver(cases, (ctx, { path }, mode, spec) => {
  const { native, prototype } = shell(ctx,path);
  const n = native.length;
  const slots = [...native].map(c => typedSlots(ctx, path, c));
  const payload = [1,2,3,4,5,6,7,8];
  const ab = ctx.ArrayBuffer;
  const targets = new Set(), buffers = new Set(), controls = [];
  const pairs = n*n;
  const finish = sameChecks(ctx, path, Array.from({ length: pairs }, () =>
    [[ab.prototype,ab.prototype],[ab,ab]]).flat());
  let reads = 0, donor, copy;
  function fresh(view, buf, index) {
    assert.ok(!targets.has(view), path);
    assert.ok(!buffers.has(buf), path);
    targets.add(view);
    buffers.add(buf);
    slots[index].state(view,buf,payload.length,false);
    assert.deepEqual([...view],payload,path);
    assert.equal(Object.getOwnPropertyDescriptor(buf,"constructor"),undefined,path);
  }
  function poison(donor) {
    const own = Object.getOwnPropertyDescriptor(donor.buffer,"constructor");
    assert.equal(own.writable,true,path);
    assert.equal(own.enumerable,true,path);
    assert.equal(own.configurable,true,path);
    assert.equal(Object.getPrototypeOf(own.value),ctx.Object.prototype,path);
    const d = Object.getOwnPropertyDescriptor(own.value,Symbol.species);
    assert.equal(typeof d.get,"function",path);
    assert.equal(d.set,undefined,path);
    assert.equal(d.enumerable,true,path);
    assert.equal(d.configurable,true,path);
    assert.deepEqual(bytesOf(donor.buffer),donor.bytes,path);
    return [d.get,own.value];
  }
  const slot = slots[0].slot;
  const getter = new Proxy(slot.get, {
    apply(fn, self, args) {
      assert.equal(args.length,0,path);
      const buffer = Reflect.apply(fn,self,args);
      const row = Math.floor(reads/(1+2*n)), step = reads++ % (1+2*n);
      assert.ok(row < n,path);
      if (step === 0) {
        fresh(self,buffer,row);
        donor = { buffer, bytes: bytesOf(buffer) };
        controls.push(donor);
      } else if (step % 2) {
        const column = (step-1)/2;
        const [getter,owner] = poison(donor);
        if (column === 0) Object.assign(donor,{ getter,owner });
        assert.equal(getter,donor.getter,path);
        assert.equal(owner,donor.owner,path);
        fresh(self,buffer,column);
        if (column === row) assert.deepEqual(bytesOf(buffer),donor.bytes,path);
        copy = { self,buffer };
      } else {
        assert.equal(self,copy.self,path);
        assert.equal(buffer,copy.buffer,path);
        assert.equal(buffer.constructor,ab,path);
        copy = undefined;
      }
      return buffer;
    },
  });
  Object.defineProperty(prototype,"buffer",{ ...slot, get: getter });
  return output => {
    Object.defineProperty(prototype,"buffer",slot);
    finish();
    assert.equal(output,undefined,path);
    assert.equal(reads,n+spec.probes,path);
    assert.equal(controls.length,n,path);
    assert.equal(targets.size,n+pairs,path);
    assert.equal(buffers.size,n+pairs,path);
    assert.equal(new Set(controls.map(row => row.getter)).size,n,path);
    // Separate counterfactual probes, only after normal Script completion.
    for (const row of controls) {
      const [fn,owner] = poison(row);
      assert.equal(fn,row.getter,path);
      assert.equal(owner,row.owner,path);
      assert.throws(() => Reflect.get(owner,Symbol.species), e =>
        Object.getPrototypeOf(e) === ctx.Error.prototype &&
        e.message === "unexpected @@species access", path);
    }
  };
});
