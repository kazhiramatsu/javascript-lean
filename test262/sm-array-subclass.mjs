import assert from "node:assert/strict";
import { Script } from "node:vm";
import { makeObserver } from "./try-flow.mjs";

const cases = new Map([
  ["test/staging/sm/class/subclassedArrayUnboxed.js",{"sha256":"8b06ff7fac5923a834c600c666b8ea5846c7eff4adf96c8a6c2072bb3b4c9b1b","kind":"subclass","probes":51,"profile":"smArraySubclass"}],
]);


function entry(value, proto, tagged, path) {
  assert.equal(Array.isArray(value),true,path);
  assert.equal(Object.getPrototypeOf(value),proto,path);
  assert.equal(value.length,1,path);
  assert.equal(0 in value,false,path);
  assert.deepEqual(Reflect.ownKeys(value),tagged ? ["length","nonIndexedProp"] : ["length"],path);
  if (tagged) {
    const d = Object.getOwnPropertyDescriptor(value,"nonIndexedProp");
    assert.equal(d.value,"uhoh",path);
    assert.equal(d.writable && d.enumerable && d.configurable,true,path);
  }
}

export const smArraySubclass = makeObserver(cases,(ctx,row,mode,spec) => {
  const {path} = row, proto = ctx.Array.prototype, sym = ctx.Symbol.iterator;
  const got = ctx.Object.getPrototypeOf, compare = ctx.assert.sameValue;
  const original = proto[sym], push = proto.push, items = [], seen = new Set();
  let phase = 0, state = "push", cursor = 0, checked = 0, actual, child;
  assert.equal("arrs" in ctx,false,path);
  proto.push = new Proxy(push,{
    apply(fn,self,args) {
      assert.equal(state,"push",path);
      assert.equal(self,ctx.arrs,path);
      assert.equal(Object.getPrototypeOf(self),proto,path);
      const i = items.length;
      assert.equal(self.length,i,path);
      assert.equal(args.length,1,path);
      assert.equal(ctx.i,Math.min(i,25),path);
      assert.equal(phase,i < 25 ? 0 : 1,path);
      if (i === 0) {
        child = Object.getPrototypeOf(args[0]);
        assert.equal(Object.getPrototypeOf(child),proto,path);
      } else entry(items[0],child,phase === 1,path);
      entry(args[0],child,false,path);
      assert.equal(items.includes(args[0]),false,path);
      const out = Reflect.apply(fn,self,args);
      items.push(args[0]);
      assert.equal(out,i+1,path);
      assert.equal(self.length,out,path);
      assert.equal(self[i],args[0],path);
      if (out === 25+phase) state = "open";
      return out;
    }
  });
  proto[sym] = new Proxy(original,{
    apply(fn,self,args) {
      assert.equal(state,"open",path);
      assert.equal(self,ctx.arrs,path);
      assert.equal(self.length,25+phase,path);
      assert.equal(args.length,0,path);
      const it = Reflect.apply(fn,self,args);
      assert.equal(seen.has(it),false,path);
      seen.add(it);
      cursor = 0;
      state = "pull";
      Object.defineProperty(it,"next",{value:new Proxy(it.next,{
        apply(next,receiver,argv) {
          assert.equal(state,"pull",path);
          assert.equal(receiver,it,path);
          assert.equal(argv.length,0,path);
          const r = Reflect.apply(next,receiver,argv);
          assert.equal(seen.has(r),false,path);
          seen.add(r);
          assert.equal(Object.getPrototypeOf(r),ctx.Object.prototype,path);
          assert.equal(r.done,cursor === 25+phase,path);
          if (r.done) {
            assert.equal(r.value,undefined,path);
            phase++;
            state = phase === 1 ? "push" : "done";
          } else {
            assert.equal(r.value,items[cursor],path);
            entry(r.value,child,phase === 1 && cursor === 0,path);
            state = "get";
          }
          return r;
        }
      })});
      return it;
    }
  });
  ctx.Object.getPrototypeOf = new Proxy(got,{
    apply(fn,self,args) {
      assert.equal(state,"get",path);
      assert.equal(self,ctx.Object,path);
      assert.equal(args.length,1,path);
      assert.equal(args[0],items[cursor],path);
      actual = Reflect.apply(fn,self,args);
      assert.equal(actual,child,path);
      state = "compare";
      return actual;
    }
  });
  ctx.assert.sameValue = new Proxy(compare,{
    apply(fn,self,args) {
      assert.equal(state,"compare",path);
      assert.equal(args.length,2,path);
      assert.equal(args[0],actual,path);
      assert.equal(args[1],child,path);
      const out = Reflect.apply(fn,self,args);
      assert.equal(out,undefined,path);
      checked++;
      cursor++;
      state = "pull";
      return out;
    }
  });
  return result => {
    proto.push = push;
    proto[sym] = original;
    ctx.Object.getPrototypeOf = got;
    ctx.assert.sameValue = compare;
    assert.equal(result,undefined,path);
    assert.equal(phase,2,path);
    assert.equal(state,"done",path);
    assert.equal(checked,spec.probes,path);
    assert.equal(items.length,26,path);
    assert.equal(seen.size,55,path);
    assert.equal(ctx.arrs.length,26,path);
    const ctor = new Script("foo").runInContext(ctx,{timeout:1000});
    assert.equal(ctor.prototype,child,path);
    assert.equal(Object.getPrototypeOf(ctor),ctx.Array,path);
    for (let i=0;i<26;i++) {
      assert.equal(ctx.arrs[i],items[i],path);
      entry(ctx.arrs[i],child,i === 0,path);
    }
  };
});
