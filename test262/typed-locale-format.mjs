import assert from "node:assert/strict";
import { factoryRoster } from "./typed-callback.mjs";

// Keep locale data opaque. Check the same primitives and separator
// against the pristine host formatter before invoking the source.
export function observeFormat(ctx,{path,big,site,length:internal,profile},mode) {
  const capture = profile === "typedLocaleCapture";
  if (capture) assert.ok(mode === "sloppy" || mode === "strict",path);
  const roster = factoryRoster(ctx,big,!!internal);
  const name = big ? "testWithBigIntTypedArrayConstructors" : "testWithTypedArrayConstructors";
  const proto = (big ? ctx.BigInt : ctx.Number).prototype;
  const native = proto.toLocaleString;
  const standard = ctx.TypedArray.prototype;
  const measure = Object.getOwnPropertyDescriptor(standard,"length").get;
  const inputs = (internal ? [42,43] : site ? [42,0] : [42,0,43]).map(big ? BigInt : Number);
  const separator = Reflect.apply(ctx.Array.prototype.toLocaleString,ctx.Array.of("",""),[]);
  assert.equal(typeof separator,"string",path);
  const expected = site ? ["hacks1","hacks2"] : inputs.map(x => Reflect.apply(native,x,[]));
  const result = expected.join(separator);
  let cursor = 0, calls = 0, shared = 0, current;

  if (internal) ctx.Object.defineProperty = new Proxy(ctx.Object.defineProperty,{
    apply(fn,self,args) {
      const [target,key,desc] = args;
      assert.equal(args.length,3,path);
      assert.equal(key,"length",path);
      assert.equal(desc,ctx.desc,path);
      assert.deepEqual(Reflect.ownKeys(desc),["get"],path);
      assert.equal(typeof desc.get,"function",path);
      if (!current) {
        assert.equal(shared++,0,path);
        assert.equal(target,standard,path);
      } else {
        assert.equal(current.phase,"prepared",path);
        if (current.defines++ === 0) assert.equal(target,current.ctor.prototype,path);
        else current.view = target;
      }
      const out = Reflect.apply(fn,self,args);
      assert.equal(out,target,path);
      const own = Object.getOwnPropertyDescriptor(target,key);
      assert.deepEqual([own.get,own.set,own.configurable,own.enumerable],
        [desc.get,undefined,target === standard,false],path);
      assert.equal(ctx.getCalls,0,path);
      return out;
    }
  });
  function captureReceiver(i) {
    const saved = ctx.calls;
    assert.equal(Object.getPrototypeOf(saved),ctx.Array.prototype,path);
    assert.equal(saved.length,i+1,path);
    if (mode === "strict") assert.equal(saved[i],inputs[i],path);
    else {
      assert.equal(typeof saved[i],"object",path);
      assert.equal(Object.getPrototypeOf(saved[i]),proto,path);
      assert.equal(Reflect.apply(proto.valueOf,saved[i],[]),inputs[i],path);
      if (i) assert.notEqual(saved[i],saved[i-1],path);
    }
  }
  function watchPrimitive(fn,self,args) {
    if (current.phase === "prepared") {
      assert.ok(!internal && !site,path);
      const i = current.pre++;
      assert.equal(self,inputs[i],path);
      assert.equal(args.length,0,path);
      const text = Reflect.apply(fn,self,args);
      assert.equal(text,expected[i],path);
      return text;
    }
    assert.equal(current.phase,"inside",path);
    const i = current.visits++;
    assert.ok(i < inputs.length,path);
    assert.equal(self,inputs[i],path);
    if (args.length) assert.deepEqual([...args],[undefined,undefined],path);
    if (site) assert.equal(capture ? ctx.calls.length : ctx.calls,i,path);
    const value = Reflect.apply(fn,self,args);
    if (!site || capture) {
      if (capture) captureReceiver(i);
      assert.equal(value,expected[i],path);
      return value;
    }
    assert.equal(ctx.calls,i,path);
    assert.equal(Object.getPrototypeOf(value),ctx.Object.prototype,path);
    assert.notEqual(value,current.previous,path);
    current.previous = value;
    const fallback = site === "valueof";
    if (fallback) assert.equal(value.toString,undefined,path);
    else value.valueOf = new Proxy(value.valueOf,{apply() { assert.fail(path); }});
    const key = fallback ? "valueOf" : "toString";
    assert.ok(Object.hasOwn(value,key),path);
    value[key] = new Proxy(value[key],{
      apply(callback,receiver,values) {
        assert.equal(receiver,value,path);
        assert.equal(values.length,0,path);
        assert.equal(ctx.calls,i,path);
        const text = Reflect.apply(callback,receiver,values);
        assert.equal(ctx.calls,i+1,path);
        assert.equal(text,expected[i],path);
        return text;
      }
    });
    return value;
  }
  standard.toLocaleString = new Proxy(standard.toLocaleString,{
    apply(fn,self,args) {
      assert.equal(current.phase,"prepared",path);
      assert.equal(current.pre,(!internal && !site) ? inputs.length : 0,path);
      assert.equal(args.length,0,path);
      assert.equal(Object.getPrototypeOf(self),current.ctor.prototype,path);
      if (internal) {
        assert.equal(self,current.view,path);
        assert.equal(current.defines,2,path);
        assert.equal(ctx.getCalls,0,path);
      }
      current.view = self;
      assert.equal(Reflect.apply(measure,self,[]),inputs.length,path);
      assert.deepEqual(inputs.map((_,i)=>self[i]),inputs,path);
      current.phase = "inside";
      const answer = Reflect.apply(fn,self,args);
      assert.equal(answer,result,path);
      assert.equal(current.visits,inputs.length,path);
      if (internal) assert.equal(ctx.getCalls,0,path);
      current.phase = "observed";
      return answer;
    }
  });
  ctx.assert.sameValue = new Proxy(ctx.assert.sameValue,{
    apply(fn,self,args) {
      const i = current.checked++;
      assert.equal(current.phase,i ? "next" : "observed",path);
      const wanted = internal ? 0 : i ? 2 : result;
      assert.deepEqual([args[0],args[1]],[wanted,wanted],path);
      current.phase = site && !i ? "next" : "done";
      return Reflect.apply(fn,self,args);
    }
  });
  if (capture) ctx.compareArray = new Proxy(ctx.compareArray,{
    apply(fn,self,args) {
      assert.equal(current.phase,"next",path);
      assert.equal(args.length,2,path);
      assert.equal(args[1],current.view,path);
      assert.notEqual(args[0],args[1],path);
      assert.notEqual(args[0].buffer,args[1].buffer,path);
      assert.equal(Object.getPrototypeOf(args[0]),current.ctor.prototype,path);
      assert.deepEqual(Array.from(args[0]),inputs,path);
      const equal = Reflect.apply(fn,self,args);
      assert.equal(equal,true,path);
      current.phase = "done";
      return equal;
    }
  });
  ctx[name] = new Proxy(ctx[name],{
    apply(fn,self,args) {
      assert.equal(calls++,0,path);
      assert.equal(args.length,internal ? 3 : 1,path);
      if (internal) {
        assert.equal(args[1],null,path);
        assert.deepEqual(Array.from(args[2]),["passthrough"],path);
      } else {
        assert.equal(ctx.separator,separator,path);
        if (site) assert.equal(ctx.expected,result,path);
      }
      assert.equal(proto.toLocaleString !== native,!!site,path);
      proto.toLocaleString = new Proxy(proto.toLocaleString,{apply:watchPrimitive});
      const visit = new Proxy(args[0],{
        apply(body,receiver,pair) {
          const row = roster[cursor++];
          assert.equal(pair.length,2,path);
          assert.equal(pair[0],row.ctor,path);
          assert.equal(pair[1].name,row.name,path);
          current = {ctor:row.ctor,pre:0,visits:0,defines:0,checked:0,phase:"new"};
          const maker = new Proxy(pair[1],{
            apply(factory,that,input) {
              assert.equal(current.phase,"new",path);
              assert.equal(input.length,1,path);
              assert.deepEqual(Array.from(input[0]),inputs,path);
              const out = Reflect.apply(factory,that,input);
              current.phase = "prepared";
              return out;
            }
          });
          const answer = Reflect.apply(body,receiver,[pair[0],maker]);
          assert.equal(current.phase,"done",path);
          assert.equal(current.checked,site && !capture ? 2 : 1,path);
          current = undefined;
          return answer;
        }
      });
      return Reflect.apply(fn,self,[visit,...args.slice(1)]);
    }
  });
  return completion => {
    assert.equal(completion,undefined,path);
    assert.deepEqual([calls,cursor,shared],[1,roster.length,internal?1:0],path);
    if (internal) assert.equal(ctx.getCalls,0,path);
  };
}
