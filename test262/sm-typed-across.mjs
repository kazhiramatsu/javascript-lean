import assert from "node:assert/strict";
import { makeObserver } from "./try-flow.mjs";
import { shell } from "./sm-typed-shell.mjs";
import { foreignGate } from "./sm-typed-foreign.mjs";

const cases = new Map([
  ["test/staging/sm/TypedArray/Tconstructor-fromTypedArray-byteLength.js",{"sha256":"68177aed611133d1efff2ccc24d19f24fbe96310837193a30ca10eb2c179a054","kind":"across","probes":1010,"profile":"smTypedAcross","evals":400,"dynamic":true}],
]);

const gate = foreignGate(cases,"smTypedAcross");
export const verifyEval = gate.verifyEval;

export const smTypedAcross = makeObserver(cases,(ctx,row,mode,spec,source) => {
  const { path } = row;
  const { native, all, prototype } = shell(ctx,path);
  const payload = [1,2,3], n = all.length, types = native.length;
  const views = new Map(), buffers = new Set();
  const descriptor = Object.getOwnPropertyDescriptor(prototype,"buffer");
  const original = view => Reflect.apply(descriptor.get,view,[]);
  const reads = [];
  let value, peer, donor, local, count = 0, helper = 0, consumed = 0;
  function inspect(view,c,global,shared,fresh) {
    const b = original(view);
    if (fresh) {
      assert.ok(!views.has(view) && !buffers.has(b),path);
      views.set(view,b);
      buffers.add(b);
    } else assert.equal(views.get(view),b,path);
    assert.equal(Object.getPrototypeOf(view),c.prototype,path);
    assert.equal(view.byteOffset,0,path);
    assert.equal(view.length,payload.length,path);
    assert.deepEqual([...view],payload,path);
    assert.equal(Object.getPrototypeOf(b),shared
      ? global.SharedArrayBuffer.prototype : global.ArrayBuffer.prototype,path);
    assert.equal(b.byteLength,payload.length*c.BYTES_PER_ELEMENT,path);
    return b;
  }

  const plan = [];
  for (let i = 0; i < n; i++) {
    if (i >= types) plan.push(["source",i,-1]);
    for (let j = 0; j < n; j++) {
      if (j >= types) plan.push(["destination",i,j]);
      plan.push(["local",i,j],["peer",i,j]);
    }
  }
  assert.equal(plan.length,spec.probes,path);
  Object.defineProperty(prototype,"buffer",{...descriptor,get:new Proxy(descriptor.get,{
    apply(fn,self,args) {
      assert.equal(args.length,0,path);
      const b = Reflect.apply(fn,self,args);
      reads.push([self,b]);
      return b;
    },
  })});
  const realm = gate.install(ctx,row,spec,source,global => {
    peer = global;
    return k => {
      const i = Math.floor(k/n), j = k%n;
      const c = all[j];
      assert.deepEqual(plan[count],["peer",i,j],path);
      assert.equal(ctx.constructor,all[i],path);
      assert.equal(ctx.constructor2,c,path);
      assert.equal(ctx.copied,local,path);
      assert.equal(ctx.tarr,donor,path);
      assert.equal(global.tarr,donor,path);
      assert.equal(ctx.g,global,path);
      assert.equal(value,undefined,path);
      const base = global[c.name];
      assert.equal(typeof base,"function",path);
      assert.notEqual(base,c,path);
      // The foreign global has no shared subclasses. The name selects a
      // native typed array even for a caller-side shared constructor.
      assert.equal(base.BYTES_PER_ELEMENT,c.BYTES_PER_ELEMENT,path);
      return {
        text:"new "+c.name+"(tarr);",
        result(v) {
          inspect(v,base,global,false,true);
          inspect(local,c,ctx,j>=types,false);
          inspect(donor,all[i],ctx,i>=types,false);
          value = v;
        },
      };
    };
  });
  ctx.assert.sameValue = new Proxy(ctx.assert.sameValue,{
    apply(fn,receiver,args) {
      assert.ok(count < plan.length,path);
      assert.equal(receiver,ctx.assert,path);
      assert.equal(args.length,2,path);
      const [kind,i,j] = plan[count++];
      assert.equal(ctx.constructor,all[i],path);
      if (j >= 0) assert.equal(ctx.constructor2,all[j],path);
      if (kind === "source" || kind === "destination") {
        const index = kind === "source" ? i : j;
        assert.equal(reads.length,2,path);
        const [[temporary,plain],[result,shared]] = reads;
        assert.equal(inspect(temporary,native[index%types],ctx,false,true),plain,path);
        assert.equal(inspect(result,all[index],ctx,true,true),shared,path);
        assert.equal(args[0],shared,path);
        assert.equal(args[1],shared,path);
        if (kind === "source") donor = result;
        else local = result;
        helper++;
      } else {
        if (j === 0 && kind === "local" && i < types) {
          donor = ctx.tarr;
          inspect(donor,all[i],ctx,false,true);
        }
        assert.equal(ctx.tarr,donor,path);
        inspect(donor,all[i],ctx,i>=types,false);
        const c = all[j];
        if (kind === "local") {
          assert.equal(reads.length,1,path);
          if (j < types) local = ctx.copied;
          assert.equal(ctx.copied,local,path);
          assert.equal(reads[0][0],local,path);
          assert.equal(inspect(local,c,ctx,j>=types,j<types),reads[0][1],path);
        } else {
          assert.equal(reads.length,0,path);
          assert.equal(ctx.copied,value,path);
          inspect(value,peer[c.name],peer,false,false);
          value = undefined;
          consumed++;
        }
        const bytes = payload.length*c.BYTES_PER_ELEMENT;
        assert.equal(args[0],bytes,path);
        assert.equal(args[1],bytes,path);
      }
      reads.length = 0;
      const output = Reflect.apply(fn,receiver,args);
      assert.equal(output,undefined,path);
      return output;
    },
  });
  return output => {
    assert.equal(output,undefined,path);
    assert.equal(realm(),peer,path);
    assert.equal(value,undefined,path);
    assert.equal(count,spec.probes,path);
    assert.equal(consumed,spec.evals,path);
    assert.equal(helper,210,path);
    assert.equal(reads.length,0,path);
    assert.equal(views.size,20+400+400+210,path);
    assert.equal(buffers.size,views.size,path);
    assert.equal(peer.tarr,ctx.tarr,path);
    assert.equal(ctx.constructor,all[n-1],path);
    assert.equal(ctx.constructor2,all[n-1],path);
    assert.deepEqual([...ctx.arr],payload,path);
  };
});
