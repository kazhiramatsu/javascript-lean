import { Script } from "node:vm";
import assert from "node:assert/strict";

const folder = "test/built-ins/TypedArrayConstructors/ctors/";
const bound = folder+"buffer-arg/resizable-out-of-bounds.js";

export function constructionProfile(path) {
  if (path === bound) return "typedRABBound";
}

// The watched realm exposes its lexical roster through a fixed Script.
// Replace each entry with a monitor forwarding to the original constructor
// as both target and NewTarget. The unmodified realm runs separately.
export function observeBound(ctx,path,roster) {
  const entries = new Script("ctors",{filename:"typed-rab-bound.js"}).runInContext(ctx,{timeout:1000});
  const expected = [];
  let block,index = 0,phase = "initial";
  ctx.CreateResizableArrayBuffer = new Proxy(ctx.CreateResizableArrayBuffer,{
    apply(fn,self,args) {
      assert.equal(phase,"initial",path);
      assert.deepEqual(Array.from(args),[40,80],path);
      block = Reflect.apply(fn,self,args);
      assert.ok(block.resizable,path);
      assert.equal(block.byteLength,40,path);
      assert.equal(block.maxByteLength,80,path);
      phase = "assert";
      return block;
    }
  });
  for (const [i,C] of roster.entries()) {
    const w = C.BYTES_PER_ELEMENT;
    expected.push({C,args:[0,40/w+1],width:true},
      {C,args:[40-w,2],width:true},{C,args:[40,1],branch:true});
    if (w>1) expected.push({C,args:[1,1]},{C,args:[1]});
    entries[i] = new Proxy(C,{
      get(fn,property,receiver) {
        const value = Reflect.get(fn,property,receiver);
        if (property === "BYTES_PER_ELEMENT") {
          assert.equal(value,w,path);
          if (phase === "branch") {
            assert.equal(expected[index-1].C,fn,path);
            phase = "assert";
          } else {
            assert.equal(phase,"width",path);
            assert.equal(expected[index].C,fn,path);
            phase = "call";
          }
        }
        return value;
      },
      construct(fn,args,target) {
        assert.equal(target,entries[i],path);
        assert.equal(phase,"call",path);
        assert.equal(expected[index].C,fn,path);
        assert.equal(args[0],block,path);
        assert.deepEqual(Array.from(args).slice(1),expected[index].args,path);
        try { Reflect.construct(fn,args,fn); }
        catch (error) {
          assert.equal(Object.getPrototypeOf(error),ctx.RangeError.prototype,path);
          assert.equal(block.byteLength,40,path);
          phase = "caught";
          throw error;
        }
        assert.fail(path);
      }
    });
  }
  ctx.assert.throws = new Proxy(ctx.assert.throws,{
    apply(fn,self,args) {
      assert.equal(phase,"assert",path);
      assert.equal(args.length,2,path);
      assert.equal(args[0],ctx.RangeError,path);
      phase = expected[index].width ? "width" : "call";
      const output = Reflect.apply(fn,self,args);
      assert.equal(phase,"caught",path);
      phase = expected[index++].branch ? "branch" : "assert";
      return output;
    }
  });
  return completion => {
    assert.equal(completion,undefined,path);
    assert.equal(phase,"assert",path);
    assert.equal(index,expected.length,path);
    assert.deepEqual(Array.from(new ctx.Uint8Array(block)),Array(40).fill(0),path);
  };
}
