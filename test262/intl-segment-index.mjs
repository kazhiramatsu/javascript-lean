import assert from "node:assert/strict";

const folder = "test/intl402/Segmenter/prototype/segment/containing/";

// A distinct initialized realm per observed execution. The original
// script is first run independently without any instrumentation.
export function traceIntlSegmentIndex(ctx,script,path) {
  const throwing = path === folder + "index-throws.js";
  assert.ok(throwing || path === folder + "out-of-bound-index.js",path);
  const service = Object.getOwnPropertyDescriptor(ctx.Intl,"Segmenter");
  const ctor = service.value;
  const method = Object.getOwnPropertyDescriptor(ctor.prototype,"segment");
  const sample = Reflect.apply(method.value,new ctor(),[""]);
  const base = Object.getPrototypeOf(sample);
  const member = Object.getOwnPropertyDescriptor(base,"containing");
  const choices = [undefined,"grapheme","word","sentence"];
  const text = "a b c";
  const width = throwing ? 8 : 14;
  const log = [];
  let rows = 0, count = 0, source, current;
  const references = [];
  const create = new Proxy(ctor,{
    construct(fn,args,target) {
      assert.equal(count,rows * width,path);
      assert.ok(rows < choices.length,path);
      assert.equal(args.length,2,path);
      assert.equal(args[0],undefined,path);
      assert.deepEqual(Reflect.ownKeys(args[1]),["granularity"],path);
      assert.equal(args[1].granularity,choices[rows],path);
      source = Reflect.construct(fn,args,target);
      assert.equal(Object.getPrototypeOf(source),ctor.prototype,path);
      current = undefined;
      rows++;
      return source;
    },
  });
  const start = new Proxy(method.value,{
    apply(fn,self,args) {
      assert.equal(self,source,path);
      assert.equal(current,undefined,path);
      assert.equal(args.length,1,path);
      assert.equal(args[0],text,path);
      current = Reflect.apply(fn,self,args);
      assert.equal(Object.getPrototypeOf(current),base,path);
      return current;
    },
  });
  function observe(fn,self,args,i) {
    const index = args[0];
    const keys = ["toString","valueOf",Symbol.toPrimitive];
    const key = keys[i - 11];
    assert.deepEqual(Reflect.ownKeys(index),[key],path);
    assert.equal(Object.getPrototypeOf(index),ctx.Object.prototype,path);
    const own = Object.getOwnPropertyDescriptor(index,key);
    const inherited = Object.getOwnPropertyDescriptor(ctx.Object.prototype,"valueOf");
    function wrap(desc,name,expected,params) {
      return {...desc,value:new Proxy(desc.value,{
        apply(method,receiver,argv) {
          assert.equal(receiver,index,path);
          assert.deepEqual(Array.from(argv),params,path);
          const value = Reflect.apply(method,receiver,argv);
          assert.equal(value,expected,path);
          log.push(name);
          return value;
        },
      })};
    }
    try {
      if (i === 11) Object.defineProperty(ctx.Object.prototype,"valueOf",
        wrap(inherited,"inherited",index,[]));
      Object.defineProperty(index,key,wrap(own,keys[i-11],
        ["-1",text.length,-1][i-11],i === 13 ? ["number"] : []));
      return Reflect.apply(fn,self,args);
    } finally {
      if (i === 11) Object.defineProperty(ctx.Object.prototype,"valueOf",inherited);
      Object.defineProperty(index,key,own);
    }
  }
  const indexed = new Proxy(member.value,{
    apply(fn,self,args) {
      assert.equal(self,current,path);
      assert.ok(rows > 0 && count < rows * width,path);
      assert.equal(args.length,1,path);
      const i = count++ % width;
      const value = args[0];
      if (rows === 1) references.push(value);
      else assert.equal(value,references[i],path);
      if (throwing) {
        if (i === 0) {
          assert.equal(typeof value,"symbol",path);
          assert.equal(value.description,undefined,path);
        } else {
          assert.equal(value,[null,0n,-1n,1n,0n,1n,-1n,BigInt(text.length)][i],path);
        }
        try {
          Reflect.apply(fn,self,args);
        } catch (error) {
          assert.equal(Object.getPrototypeOf(error),ctx.TypeError.prototype,path);
          log.push("typeError");
          throw error;
        }
        assert.fail(path);
      }
      if (i < 11) {
        const expected = [text.length,text.length+0.1,-1,-2,"-1","-2","-1.1",
          Infinity,-Infinity,"Infinity","-Infinity"];
        assert.equal(value,expected[i],path);
        assert.equal(Reflect.apply(fn,self,args),undefined,path);
      } else {
        assert.equal(observe(fn,self,args,i),undefined,path);
      }
      return undefined;
    },
  });
  try {
    Object.defineProperty(ctx.Intl,"Segmenter",{...service,value:create});
    Object.defineProperty(ctor.prototype,"segment",{...method,value:start});
    Object.defineProperty(base,"containing",{...member,value:indexed});
    const result = script.runInContext(ctx,{timeout:1500});
    assert.equal(result,undefined,path);
    assert.equal(rows,choices.length,path);
    assert.equal(count,rows * width,path);
    const sequence = throwing ? Array(width).fill("typeError")
      : ["inherited","toString","valueOf",Symbol.toPrimitive];
    assert.deepEqual(log,choices.flatMap(() => sequence),path);
  } finally {
    Object.defineProperty(ctx.Intl,"Segmenter",service);
    Object.defineProperty(ctor.prototype,"segment",method);
    Object.defineProperty(base,"containing",member);
  }
}
