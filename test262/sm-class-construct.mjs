import assert from "node:assert/strict";
import { Script } from "node:vm";
import { makeObserver } from "./try-flow.mjs";

const cases = new Map([
  ["test/staging/sm/class/constructorCalled.js",{"sha256":"490b129ee440e61ec1d5f7eb12f5d8127751be6fe21abd800c902c0ae9b995c9","kind":"record","probes":10,"profile":"smClassConstruct"}],
  ["test/staging/sm/class/defaultConstructorBase.js",{"sha256":"636d4a476ff43372e30b97543c754f27d7ec9539bf8e3f0a6f9f9d0289a36156","kind":"default","probes":5,"profile":"smClassConstruct"}],
]);


function read(ctx,name) {
  return new Script(name).runInContext(ctx,{timeout:1000});
}

function recorder(ctx,path) {
  const names = ["a","aExpr","b","bExpr","c","cExpr","d","dExpr"];
  const calls = [4,true,4,true,...Array(6).fill(true)];
  return {
    check(i,v) {
      assert.equal(v,calls[i],path);
      assert.equal(ctx.called,v === true,path);
    },
    finish() {
      assert.equal(ctx.called,true,path);
      const slot = Object.getOwnPropertyDescriptor(ctx,"called");
      assert.equal(slot.writable,true,path);
      assert.equal(slot.enumerable,true,path);
      assert.equal(slot.configurable,false,path);
      const identities = new Set();
      for (const [i,name] of names.entries()) {
        const c = read(ctx,name);
        assert.equal(Object.hasOwn(ctx,name),i % 2 === 1,path);
        assert.equal(c.name,name,path);
        assert.equal(c.length,i < 2 ? 1 : 0,path);
        assert.equal(Object.getPrototypeOf(c),ctx.Function.prototype,path);
        const p = c.prototype;
        assert.equal(Object.getPrototypeOf(p),ctx.Object.prototype,path);
        identities.add(c);
        identities.add(p);
        const d = Object.getOwnPropertyDescriptor(p,"constructor");
        assert.equal(d.enumerable,false,path);
        assert.equal(d.configurable,true,path);
        assert.equal(d.writable,true,path);
        if (i < 6) assert.equal(d.value,c,path);
        else {
          assert.notEqual(d.value,c,path);
          assert.equal(d.value.name,"constructor",path);
          assert.equal(Object.hasOwn(d.value,"prototype"),false,path);
          identities.add(d.value);
        }
        assert.equal(Object.hasOwn(p,"method"),i >= 2 && i < 6,path);
      }
      assert.equal(identities.size,18,path);
    }
  };
}

function implicit(ctx,path) {
  const proto = read(ctx,"Object.getPrototypeOf((function*(){}).prototype)");
  const get = ctx.Object.getPrototypeOf, next = proto.next;
  const events = [];
  let first, receiver, parent, result;
  ctx.Object.getPrototypeOf = new Proxy(get,{apply(fn,self,args) {
    assert.equal(self,ctx.Object,path);
    assert.equal(args.length,1,path);
    first = args[0];
    parent = Reflect.apply(fn,self,args);
    assert.equal(Object.getPrototypeOf(first),parent,path);
    events.push("prototype");
    return parent;
  }});
  proto.next = new Proxy(next,{apply(fn,self,args) {
    assert.equal(args.length,0,path);
    receiver = self;
    result = Reflect.apply(fn,self,args);
    assert.equal(Object.getPrototypeOf(result),ctx.Object.prototype,path);
    assert.deepEqual(Reflect.ownKeys(result),["value","done"],path);
    assert.equal(result.done,true,path);
    assert.equal(result.value,2,path);
    events.push("next");
    return result;
  }});
  return {
    check(i,v) {
      assert.equal(v,[parent,1,2,3,42][i],path);
      events.push("same");
    },
    finish() {
      ctx.Object.getPrototypeOf = get;
      proto.next = next;
      assert.deepEqual(events,["prototype","same","same","next","same","same","same"],path);
      const C = read(ctx,"base"), p = C.prototype;
      assert.equal(C.name,"base",path);
      assert.equal(C.length,0,path);
      assert.equal(p,parent,path);
      assert.equal(p.constructor,C,path);
      assert.equal(Object.getPrototypeOf(first),p,path);
      assert.deepEqual(Reflect.ownKeys(first),[],path);
      assert.equal(Object.getPrototypeOf(receiver),p.gen.prototype,path);
      assert.equal(Object.getPrototypeOf(p.gen.prototype),proto,path);
      assert.notEqual(receiver,result,path);
      assert.equal(Object.hasOwn(p,"method"),true,path);
      assert.equal(Object.hasOwn(p,"sMethod"),false,path);
      assert.equal(Object.hasOwn(C,"sMethod"),true,path);
      const d = Object.getOwnPropertyDescriptor(p,"answer");
      assert.equal(d.get.name,"get answer",path);
      assert.equal(d.set,undefined,path);
    }
  };
}

export const smClassConstruct = makeObserver(cases,(ctx,{path},mode,spec) => {
  const watch = spec.kind === "record" ? recorder(ctx,path) : implicit(ctx,path);
  let n = 0;
  ctx.assert.sameValue = new Proxy(ctx.assert.sameValue,{apply(fn,self,args) {
    assert.equal(self,ctx.assert,path);
    assert.equal(args.length,2,path);
    assert.equal(args[0],args[1],path);
    watch.check(n++,args[0]);
    const result = Reflect.apply(fn,self,args);
    assert.equal(result,undefined,path);
    return result;
  }});
  return result => {
    assert.equal(result,undefined,path);
    assert.equal(n,spec.probes,path);
    watch.finish();
  };
});
