import assert from "node:assert/strict";
import { Script } from "node:vm";
import { scriptContext } from "./realm.mjs";
import { makeObserver } from "./try-flow.mjs";
import { shell } from "./sm-typed-shell.mjs";
import { observeClassThrows } from "./sm-class-loop.mjs";

const cases = new Map([
  ["test/staging/sm/TypedArray/iterator-next-with-detached.js",{"sha256":"990aadbc6ca43e7cfc1a07a40164916d4bd6a0af5ec2b8081f502c67fd239f51","kind":"mixed","probes":650,"profile":"smTypedEnd","hosts":1,"transfers":120}],
]);

// This profile installs both $262 hooks itself after the source and helper
// checks. The peer gets only detachArrayBuffer and has no dynamic compiler.
// A successful transfer must affect exactly the active view and buffer.
export const smTypedEnd = makeObserver(cases,(ctx,{path},mode,spec) => {
  const { native, prototype } = shell(ctx,path);
  const root = new Script("globalThis").runInContext(ctx,{timeout:1000});
  assert.equal("$262" in root,false,path);
  const slot = k => Object.getOwnPropertyDescriptor(prototype,k).get;
  const getLength = slot("length"), getBuffer = slot("buffer"), getBytes = slot("byteLength");
  const iteratorProto = Object.getPrototypeOf(new ctx.Array()[Symbol.iterator]());
  const originalNext = iteratorProto.next;
  const originalValues = prototype.values;
  assert.equal(originalValues,prototype[Symbol.iterator],path);
  const views = new Set(), buffers = new Set(), iterators = new Map(), results = new Set();
  const transfers = [0,0];
  let foreign, anchor, current, awaitCheck, awaitThrow, metas = 0;
  let allocated = 0, finished = 0, verified = 0, thrown = 0, claims = 0;

  function identities(it) {
    assert.equal(ctx.arr,it.view,path);
    assert.equal(ctx.buffer,it.buffer,path);
    assert.equal(ctx.iterator,it.iterator,path);
    assert.equal(ctx.thisNext,iteratorProto.next,path);
    assert.equal(ctx.iteratorFunction,prototype[Symbol.iterator],path);
    assert.equal(Reflect.apply(getBuffer,it.view,[]),it.buffer,path);
    assert.equal(Object.getPrototypeOf(it.iterator),iteratorProto,path);
    assert.equal(Object.getPrototypeOf(it.view),it.ctor.prototype,path);
    assert.equal(Object.getPrototypeOf(it.buffer),it.owner.ArrayBuffer.prototype,path);
  }
  function environment(global,index) {
    const proto = global.ArrayBuffer.prototype;
    const move = proto.transfer;
    const detached = Object.getOwnPropertyDescriptor(proto,"detached").get;
    return function detachArrayBuffer(buffer) {
      assert.equal(arguments.length,1,path);
      assert.equal(this,global.$262,path);
      const it = current;
      assert.ok(it && !it.empty,path);
      assert.equal(it.owner,global,path);
      assert.equal(it.buffer,buffer,path);
      assert.equal(it.transfer,false,path);
      assert.equal(it.count,[3,2,1][it.which],path);
      assert.equal(awaitCheck,undefined,path);
      identities(it);
      assert.equal(Reflect.apply(detached,buffer,[]),false,path);
      assert.equal(buffer.byteLength,2*it.ctor.BYTES_PER_ELEMENT,path);
      assert.equal(Reflect.apply(getLength,it.view,[]),2,path);
      assert.equal(it.view[0],1,path);
      assert.equal(it.view[1],2,path);
      const moved = Reflect.apply(move,buffer,[0]);
      assert.notEqual(moved,buffer,path);
      assert.equal(Reflect.apply(detached,moved,[]),false,path);
      assert.equal(moved.byteLength,0,path);
      assert.equal(Reflect.apply(detached,buffer,[]),true,path);
      assert.equal(buffer.byteLength,0,path);
      assert.equal(Reflect.apply(getLength,it.view,[]),0,path);
      assert.equal(Reflect.apply(getBytes,it.view,[]),0,path);
      assert.equal(it.view[0],undefined,path);
      assert.equal(it.view[1],undefined,path);
      it.transfer = true;
      transfers[index]++;
    };
  }
  const host = Object.freeze({
    detachArrayBuffer:environment(root,0),
    createRealm() {
      assert.equal(this,host,path);
      assert.equal(arguments.length,0,path);
      assert.equal(foreign,undefined,path);
      const child = scriptContext({codeGeneration:{strings:false,wasm:false}});
      foreign = new Script("globalThis").runInContext(child,{timeout:1000});
      assert.notEqual(foreign.TypeError,ctx.TypeError,path);
      assert.notEqual(foreign.ArrayBuffer,ctx.ArrayBuffer,path);
      assert.equal("$262" in foreign,false,path);
      Object.defineProperty(foreign,"$262",{
        value:Object.freeze({detachArrayBuffer:environment(foreign,1)})
      });
      return Object.freeze({global:foreign});
    }
  });
  Object.defineProperty(ctx,"$262",{value:host});

  function selectedIt(view,iterator) {
    assert.equal(allocated,finished,path);
    assert.equal(current,undefined,path);
    assert.equal(awaitCheck,undefined,path);
    assert.equal(awaitThrow,undefined,path);
    assert.ok(!views.has(view) && !iterators.has(iterator),path);
    const buffer = Reflect.apply(getBuffer,view,[]);
    assert.ok(!buffers.has(buffer),path);
    views.add(view);
    buffers.add(buffer);
    assert.equal(Object.getPrototypeOf(iterator),iteratorProto,path);
    assert.equal(iterator.next,iteratorProto.next,path);
    const empty = Reflect.apply(getLength,view,[])===0;
    if (empty) {
      const type = anchor ? native[metas] : ctx.Uint8Array;
      assert.ok(type,path);
      assert.equal(Object.getPrototypeOf(view),type.prototype,path);
      assert.equal(Object.getPrototypeOf(buffer),ctx.ArrayBuffer.prototype,path);
      assert.equal(allocated,metas*12,path);
      const record = {empty:true,view,buffer,iterator};
      if (!anchor) anchor = record;
      else current = record;
      return record;
    }
    const i = Math.floor(allocated/12);
    const route = Math.floor((allocated%12)/3);
    const which = allocated%3;
    assert.ok(i<native.length,path);
    assert.equal(metas,i+1,path);
    assert.equal(ctx.thisGlobal,root,path);
    assert.equal(ctx.otherGlobal,foreign,path);
    const sites = [[root,root],[root,foreign],[foreign,foreign],[foreign,root]];
    const [creator,owner] = sites[route];
    const ctor = creator[native[i].name];
    assert.equal(ctx.globals.length,4,path);
    assert.equal(ctx.globals[route][0],creator,path);
    assert.equal(ctx.globals[route][1],owner,path);
    assert.equal(Object.getPrototypeOf(view),ctor.prototype,path);
    assert.equal(Object.getPrototypeOf(buffer),owner.ArrayBuffer.prototype,path);
    assert.equal(Reflect.apply(getLength,view,[]),2,path);
    assert.equal(buffer.byteLength,2*native[i].BYTES_PER_ELEMENT,path);
    assert.equal(view[0],1,path);
    assert.equal(view[1],2,path);
    allocated++;
    current = {empty:false,view,buffer,iterator,ctor,owner,which,count:0,transfer:false};
    return current;
  }
  prototype.values = prototype[Symbol.iterator] = new Proxy(originalValues,{apply(fn,self,args) {
    assert.equal(args.length,0,path);
    const iterator = Reflect.apply(fn,self,args);
    const it = selectedIt(self,iterator);
    iterators.set(iterator,it);
    return iterator;
  }});

  iteratorProto.next = new Proxy(originalNext,{apply(fn,self,args) {
    const it = iterators.get(self);
    if (!it) return Reflect.apply(fn,self,args);
    assert.equal(it,current,path);
    assert.equal(it.empty,false,path);
    assert.equal(args.length,0,path);
    assert.equal(awaitCheck,undefined,path);
    identities(it);
    if (it.transfer && it.which>0) {
      assert.equal(awaitThrow,it,path);
      assert.equal(it.count,it.which===1 ? 2 : 1,path);
      try {
        const unexpected = Reflect.apply(fn,self,args);
        assert.fail("detached active iterator returned "+typeof unexpected);
      } catch (error) {
        assert.equal(Object.getPrototypeOf(error),ctx.TypeError.prototype,path);
        assert.notEqual(error.constructor,foreign.TypeError,path);
        thrown++;
        finished++;
        current = awaitThrow = undefined;
        throw error;
      }
    }
    assert.equal(awaitThrow,undefined,path);
    assert.equal(it.transfer,it.count===3,path);
    assert.ok(it.count<=[3,1,0][it.which],path);
    const answer = Reflect.apply(fn,self,args);
    assert.ok(!results.has(answer),path);
    results.add(answer);
    assert.equal(Object.getPrototypeOf(answer),ctx.Object.prototype,path);
    assert.deepEqual(Reflect.ownKeys(answer),["value","done"],path);
    const done = it.count>=2;
    const value = done ? undefined : it.count+1;
    assert.equal(answer.value,value,path);
    assert.equal(answer.done,done,path);
    awaitCheck = {value,done,index:0};
    it.count++;
    return answer;
  }});

  ctx.assert.sameValue = new Proxy(ctx.assert.sameValue,{apply(fn,self,args) {
    assert.equal(self,ctx.assert,path);
    assert.equal(args.length,2,path);
    let expected;
    if (current?.empty===true) {
      assert.ok(anchor && anchor.iterator!==current.iterator,path);
      expected = iteratorProto.next;
      assert.equal(ctx.thisNext,expected,path);
      metas++;
      current = undefined;
    } else {
      assert.ok(awaitCheck && current,path);
      expected = awaitCheck.index===0 ? awaitCheck.value : awaitCheck.done;
      if (++awaitCheck.index===2) {
        verified++;
        awaitCheck = undefined;
        if (current.transfer) {
          assert.equal(current.which,0,path);
          assert.equal(current.count,4,path);
          current = undefined;
          finished++;
        }
      }
    }
    assert.equal(args[0],expected,path);
    assert.equal(args[1],expected,path);
    claims++;
    const output = Reflect.apply(fn,self,args);
    assert.equal(output,undefined,path);
    return output;
  }});
  const caught = observeClassThrows(ctx,path,Array(80).fill(ctx.TypeError),(_, i) => {
    assert.equal(awaitThrow,undefined,path);
    assert.equal(awaitCheck,undefined,path);
    assert.ok(current && current.transfer,path);
    assert.equal(current.which,i%2+1,path);
    assert.equal(thrown,i,path);
    awaitThrow = current;
  });
  return output => {
    assert.equal(output,undefined,path);
    caught();
    assert.equal(current,undefined,path);
    assert.equal(awaitCheck,undefined,path);
    assert.equal(awaitThrow,undefined,path);
    assert.equal(metas,10,path);
    assert.equal(allocated,spec.transfers,path);
    assert.equal(finished,allocated,path);
    assert.equal(views.size,131,path);
    assert.equal(buffers.size,131,path);
    assert.equal(iterators.size,131,path);
    assert.equal(verified,280,path);
    assert.equal(results.size,verified,path);
    assert.equal(thrown,80,path);
    assert.equal(claims+thrown,spec.probes,path);
    assert.deepEqual(transfers,[60,60],path);
  };
});
