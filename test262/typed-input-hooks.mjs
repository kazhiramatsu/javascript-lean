import assert from "node:assert/strict";
import { factoryRoster } from "./typed-callback.mjs";

// Called after the unmodified realm. A buffer maker fails inside the
// helper's own new TA(arr). No outer construct or later grow can occur.
export function observeHooks(ctx,{path,big,kind}) {
  const name = big ? "testWithBigIntTypedArrayConstructors" : "testWithTypedArrayConstructors";
  const roster = factoryRoster(ctx,big);
  const first = big ? 8n : 8;
  const direct = kind === "directThrow", exotic = kind.startsWith("exotic");
  const abrupt = kind.endsWith("Throw");
  const expected = abrupt ? ctx.Test262Error : ctx.TypeError;
  const hooks = exotic ? [ctx.Symbol.toPrimitive] : direct ? ["valueOf"] : ["valueOf","toString"];
  const counts = exotic ? [1,0] : direct ? [1] : [1,1];
  let calls = 0, cursor = 0, active;

  function watchSample(sample) {
    assert.equal(Object.getPrototypeOf(sample),ctx.Int8Array.prototype,path);
    assert.deepEqual([sample.length,sample.byteLength,sample[0]],[1,1,0],path);
    for (const key of exotic ? [...hooks,"valueOf"] : hooks) {
      const d = Object.getOwnPropertyDescriptor(sample,key);
      assert.deepEqual([typeof d.value,d.writable,d.enumerable,d.configurable],
        ["function",true,true,true],path);
      sample[key] = new Proxy(d.value,{
        apply(fn,self,args) {
          assert.equal(self,sample,path);
          assert.equal(active.phase,active.inner ? "maker" : "outer",path);
          assert.equal(active.ready,true,path);
          assert.equal(key,hooks[active.invocations++],path);
          assert.deepEqual([...args],key === ctx.Symbol.toPrimitive ? ["number"] : [],path);
          let value;
          try {
            value = Reflect.apply(fn,self,args);
          } catch (error) {
            assert.ok(abrupt && active.invocations === hooks.length,path);
            assert.equal(error.constructor,ctx.Test262Error,path);
            active.error = error;
            throw error;
          }
          assert.equal(Object.getPrototypeOf(value),ctx.Object.prototype,path);
          assert.deepEqual(Reflect.ownKeys(value),[],path);
          return value;
        }
      });
    }
  }

  function watchList(list) {
    const sym = ctx.Symbol.iterator;
    const open = new Proxy(list[sym],{
      apply(fn,self,args) {
        assert.equal(active.opens++,0,path);
        assert.equal(active.phase,active.inner ? "maker" : "outer",path);
        assert.equal(self,list,path);
        assert.equal(args.length,0,path);
        const iterator = Reflect.apply(fn,self,args);
        const next = new Proxy(iterator.next,{
          apply(advance,receiver,values) {
            assert.equal(receiver,iterator,path);
            assert.equal(values.length,0,path);
            const result = Reflect.apply(advance,receiver,values);
            const i = active.reads++;
            assert.ok(i <= 2 && active.invocations === 0,path);
            assert.equal(result.done,i === 2,path);
            assert.equal(result.value,[first,active.sample,undefined][i],path);
            if (i === 2) active.ready = true;
            return result;
          }
        });
        Object.defineProperty(iterator,"next",{value:next,configurable:true});
        return iterator;
      }
    });
    Object.defineProperty(list,sym,{value:open,configurable:true});
  }

  const rawFrom = ctx.Array.from;
  ctx.Array.from = new Proxy(rawFrom,{
    apply(fn,self,args) {
      const out = Reflect.apply(fn,self,args);
      if (!active || args[0] !== active.source) return out;
      assert.equal(args.length,1,path);
      assert.equal(self,ctx.Array,path);
      assert.equal(active.phase,"maker",path);
      assert.equal(active.copy,undefined,path);
      assert.notEqual(out,active.source,path);
      assert.equal(Object.getPrototypeOf(out),ctx.Array.prototype,path);
      assert.deepEqual([out.length,out[0]],[2,first],path);
      assert.equal(out[1],active.sample,path);
      active.copy = out;
      if (!active.like) watchList(out);
      return out;
    }
  });

  function observeError(error) {
    assert.equal(error.constructor,expected,path);
    if (abrupt) assert.equal(error,active.error,path);
    assert.equal(active.invocations,hooks.length,path);
    active.phase = "failed";
    active.caught = error;
    throw error;
  }

  function maker(fn) {
    return new Proxy(fn,{
      apply(f,self,args) {
        assert.equal(active.phase,"entered",path);
        active.phase = "maker";
        assert.equal(args.length,1,path);
        const source = args[0];
        assert.equal(Object.getPrototypeOf(source),ctx.Array.prototype,path);
        assert.deepEqual([source.length,source[0]],[2,first],path);
        active.source = source;
        active.sample = source[1];
        watchSample(active.sample);
        let output;
        try {
          output = Reflect.apply(f,self,args);
        } catch (error) {
          assert.equal(active.inner,true,path);
          return observeError(error);
        }
        assert.equal(active.inner,false,path);
        if (active.pass) {
          assert.equal(output,source,path);
          watchList(output);
        } else if (active.like) {
          assert.equal(Object.getPrototypeOf(output),ctx.Object.prototype,path);
          assert.equal(output[ctx.Symbol.iterator],undefined,path);
          assert.deepEqual([output.length,output[0]],[2,first],path);
          assert.equal(output[1],active.sample,path);
          active.ready = true;
        } else if (active.wrapper) {
          const key = ctx.Symbol.iterator;
          assert.equal(Object.getPrototypeOf(output),ctx.Object.prototype,path);
          output[key] = new Proxy(output[key],{
            apply(open,receiver,values) {
              assert.equal(receiver,output,path);
              assert.equal(values.length,0,path);
              assert.equal(active.forward++,0,path);
              return Reflect.apply(open,receiver,values);
            }
          });
        } else assert.equal(output,active.copy,path);
        active.phase = "made";
        active.input = output;
        return output;
      }
    });
  }

  function wrapper(C) {
    const proxy = new Proxy(C,{
      construct(target,args,newTarget) {
        assert.equal(active.phase,"made",path);
        active.phase = "outer";
        assert.equal(proxy,newTarget,path);
        assert.equal(args.length,1,path);
        assert.equal(args[0],active.input,path);
        try {
          Reflect.construct(target,args,target);
        } catch (error) {
          return observeError(error);
        }
        assert.fail(path);
      }
    });
    return proxy;
  }

  ctx.assert.throws = new Proxy(ctx.assert.throws,{
    apply(fn,self,args) {
      assert.equal(args[0],expected,path);
      assert.equal(active.phase,"new",path);
      active.phase = "entered";
      const value = Reflect.apply(fn,self,args);
      assert.equal(active.phase,"failed",path);
      assert.equal(active.caught.constructor,expected,path);
      active.phase = "checked";
      return value;
    }
  });
  ctx.assert.sameValue = new Proxy(ctx.assert.sameValue,{
    apply(fn,self,args) {
      assert.equal(active.phase,"checked",path);
      const n = counts[active.checks++];
      assert.deepEqual([args[0],args[1]],[n,n],path);
      return Reflect.apply(fn,self,args);
    }
  });

  ctx[name] = new Proxy(ctx[name],{
    apply(fn,self,args) {
      assert.equal(calls++,0,path);
      assert.equal(args.length,1,path);
      const visit = new Proxy(args[0],{
        apply(body,receiver,pair) {
          const row = roster[cursor++];
          assert.equal(pair.length,2,path);
          assert.equal(pair[0],row.ctor,path);
          assert.equal(pair[1].name,row.name,path);
          const factory = row.name.slice("bound ".length);
          active = {pass:factory === "makePassthrough",like:factory === "makeArrayLike",
            wrapper:factory === "makeIterable",inner:factory.endsWith("ArrayBuffer"),
            phase:"new",invocations:0,checks:0,reads:0,opens:0,forward:0,ready:false};
          const result = Reflect.apply(body,receiver,[wrapper(pair[0]),maker(pair[1])]);
          const {like,pass,wrapper:wrapped,copy,opens,reads,forward,checks,phase} = active;
          assert.deepEqual([!!copy,opens,reads,forward,checks,phase],
            [!pass,like?0:1,like?0:3,wrapped?1:0,counts.length,"checked"],path);
          active = undefined;
          return result;
        }
      });
      return Reflect.apply(fn,self,[visit]);
    }
  });
  return completion => {
    assert.equal(completion,undefined,path);
    assert.deepEqual([calls,cursor],[1,roster.length],path);
  };
}
