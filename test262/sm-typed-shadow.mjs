import assert from "node:assert/strict";
import { Script } from "node:vm";
import { makeObserver } from "./try-flow.mjs";

const cases = new Map([
  ["test/staging/sm/TypedArray/iterator.js",{"sha256":"8a52d0db4650b6e274e6f40d47e05f69d5e532a90cbab2cde93c62cb75702b16","kind":"shadow","probes":15,"profile":"smTypedShadow","hosts":1}],
]);


// Watch the retained cursor while a different realm's next method is
// installed. Use intrinsic slot getters to inspect the receiver, even for
// the branch that throws the TypeError constructor on a named length read.
export const smTypedShadow = makeObserver(cases,(ctx,{path},mode,spec) => {
  const proto = Object.getPrototypeOf(ctx.Int8Array.prototype);
  const localNext = Object.getPrototypeOf(new ctx.Array()[Symbol.iterator]());
  const slot = name => Object.getOwnPropertyDescriptor(proto,name).get;
  const length = slot("length"), buffer = slot("buffer");
  const lengths = [4,0,1,8], masks = [0,undefined,15,0];
  const expectedCounts = [0,5,6,6];
  const views = [], descriptors = [], cursors = [], results = new Set();
  let peer, remoteNext, arrayCursor, peerCreated = 0;
  let steps = 0, checks = 0, copies = 0, awaiting;
  function verifyView(i) {
    const view = views[i];
    assert.equal(Object.getPrototypeOf(view),i === 2 ? ctx.Uint8Array.prototype : ctx.Int8Array.prototype,path);
    assert.equal(Reflect.apply(length,view,[]),lengths[i],path);
    assert.equal(Reflect.apply(buffer,view,[]).byteLength,lengths[i],path);
    assert.deepEqual(Object.getOwnPropertyDescriptor(view,"length"),descriptors[i],path);
    for (let j=0;j<lengths[i];j++) assert.equal(view[j],0,path);
  }
  function monitorNext(parent,other) {
    parent.next = new Proxy(parent.next,{
      apply(fn,self,args) {
        const i = views.length-1;
        assert.ok([0,1,3].includes(i),path);
        assert.equal(other,i === 3,path);
        assert.equal(self,cursors[i],path);
        assert.equal(Object.getPrototypeOf(self),localNext,path);
        assert.equal(Object.hasOwn(self,"next"),other,path);
        if (other) {
          assert.equal(peerCreated,1,path);
          assert.equal(self.next,remoteNext,path);
          assert.equal(arrayCursor.next,remoteNext,path);
        }
        assert.equal(args.length,0,path);
        assert.equal(awaiting,undefined,path);
        const k = steps-expectedCounts[i];
        assert.ok(k >= 0 && k <= lengths[i],path);
        const output = Reflect.apply(fn,self,args);
        assert.deepEqual(Reflect.ownKeys(output),["value","done"],path);
        assert.equal(output.done,k === lengths[i],path);
        assert.equal(output.value,output.done ? undefined : 0,path);
        assert.ok(!results.has(output),path);
        results.add(output);
        steps++;
        awaiting = output.done;
        return output;
      }
    });
  }
  monitorNext(localNext,false);
  function remoteAccess() {
    peer = new Script("g2").runInContext(ctx,{timeout:1000});
    const base = peer.Array.prototype;
    const parent = Object.getPrototypeOf(new peer.Array()[Symbol.iterator]());
    assert.notEqual(parent,localNext,path);
    assert.notEqual(peer.Array,ctx.Array,path);
    monitorNext(parent,true);
    remoteNext = parent.next;
    assert.notEqual(remoteNext,localNext.next,path);
    assert.equal(base.values,base[Symbol.iterator],path);
    base.values = base[Symbol.iterator] = new Proxy(base.values,{
      apply(fn,receiver,args) {
        assert.equal(receiver,base,path);
        assert.equal(args.length,0,path);
        assert.equal(peerCreated++,0,path);
        arrayCursor = Reflect.apply(fn,receiver,args);
        assert.notEqual(arrayCursor,cursors[3],path);
        assert.equal(Object.getPrototypeOf(arrayCursor),parent,path);
        return arrayCursor;
      }
    });
  }
  ctx.Object.defineProperty = new Proxy(ctx.Object.defineProperty,{
    apply(fn,receiver,args) {
      assert.equal(receiver,ctx.Object,path);
      const i = views.length;
      assert.equal(args.length,3,path);
      assert.equal(checks,expectedCounts[i],path);
      if (i === 3) {
        assert.equal(copies,1,path);
        remoteAccess();
      }
      const view = args[0], name = args[1], desc = args[2];
      assert.equal(name,"length",path);
      assert.ok(!Object.hasOwn(view,name),path);
      assert.equal(view.length,lengths[i],path);
      assert.deepEqual(Reflect.ownKeys(desc),[i === 1 ? "get" : "value"],path);
      if (i === 1) {
        assert.equal(typeof desc.get,"function",path);
        descriptors.push({get:desc.get,set:undefined,enumerable:false,configurable:false});
      } else {
        assert.equal(desc.value,masks[i],path);
        descriptors.push({value:masks[i],writable:false,enumerable:false,configurable:false});
      }
      const output = Reflect.apply(fn,receiver,args);
      assert.equal(output,view,path);
      views.push(view);
      verifyView(i);
      return output;
    }
  });
  assert.equal(proto[Symbol.iterator],proto.values,path);
  proto.values = proto[Symbol.iterator] = new Proxy(proto.values,{
    apply(fn,self,args) {
      const i = views.length-1;
      assert.ok([0,1,3].includes(i),path);
      assert.equal(self,views[i],path);
      assert.equal(args.length,0,path);
      assert.equal(cursors[i],undefined,path);
      const output = Reflect.apply(fn,self,args);
      assert.equal(Object.getPrototypeOf(output),localNext,path);
      assert.equal(output.next,localNext.next,path);
      cursors[i] = output;
      return output;
    }
  });
  proto.set = new Proxy(proto.set,{
    apply(fn,dst,args) {
      assert.equal(copies++,0,path);
      assert.equal(views.length,3,path);
      assert.equal(Object.getPrototypeOf(dst),ctx.Uint8Array.prototype,path);
      assert.equal(dst.length,4,path);
      assert.equal(args.length,2,path);
      assert.equal(args[0],views[2],path);
      assert.equal(args[1],3,path);
      assert.equal(args[0].length,15,path);
      assert.notEqual(dst.buffer,args[0].buffer,path);
      const output = Reflect.apply(fn,dst,args);
      assert.equal(output,undefined,path);
      for (let j=0;j<4;j++) assert.equal(dst[j],0,path);
      verifyView(2);
      return output;
    }
  });
  ctx.assert.sameValue = new Proxy(ctx.assert.sameValue,{
    apply(fn,receiver,args) {
      assert.equal(typeof awaiting,"boolean",path);
      assert.equal(checks+1,steps,path);
      assert.equal(args.length,2,path);
      assert.equal(args[0],awaiting,path);
      assert.equal(args[1],awaiting,path);
      checks++;
      awaiting = undefined;
      return Reflect.apply(fn,receiver,args);
    }
  });
  return output => {
    assert.equal(output,undefined,path);
    assert.equal(steps,spec.probes,path);
    assert.equal(checks,steps,path);
    assert.equal(awaiting,undefined,path);
    assert.equal(views.length,4,path);
    assert.equal(new Set(views).size,4,path);
    assert.equal(peerCreated,1,path);
    assert.equal(copies,1,path);
    for (let i=0;i<views.length;i++) verifyView(i);
    assert.throws(() => Reflect.get(views[1],"length"),e => e === ctx.TypeError,path);
    const {a,b,c,g} = new Script("({a:i8Array,b:i8Iterator,c:iterator,g:g2})").runInContext(ctx,{timeout:1000});
    assert.equal(a,views[3],path);
    assert.equal(b,cursors[1],path);
    assert.equal(c,cursors[3],path);
    assert.equal(g,peer,path);
    assert.equal(c.next,remoteNext,path);
  };
});
