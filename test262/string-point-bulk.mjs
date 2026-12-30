import assert from "node:assert/strict";
import { Script } from "node:vm";

const path="test/staging/sm/String/fromCodePoint.js";
export const pointBulkSite=name=>name===path;
export function pointBulkMetadata(row,profile) {
  assert.equal(row.path,path);
  assert.equal(profile,"stringPointBulk",path);
  assert.equal(row.sha256,"00f97b8082ed2ec46ae71b10a6e5272487ab9603842122a11da463e25f032a18",path);
  assert.deepEqual([row.phase,row.type,row.flags,row.features,row.includes,row.harness,row.modes],
    ["positive",null,[],[],[],["assert.js","sta.js"],["sloppy","strict"]],path);
}

export function requirePointPower(ctx) {
  assert.equal(new Script("Math.pow(2,15)").runInContext(ctx,{timeout:1000}),32768,path);
}

export function tracePointBulk(ctx,script) {
  requirePointPower(ctx);
  const {Math:M,String:S,Function:F,RangeError:R,assert:A} =
    new Script("({Math,String,Function,RangeError,assert})").runInContext(ctx,{timeout:1000});
  const arrays=new Set(), count=49152;
  let powers=0, same=0, rejected=0;
  for (const name of ["sameValue","throws"]) {
    A[name]=new Proxy(A[name],{
      apply(fn,self,args) {
        if (name==="sameValue") {
          assert.equal(args.length,2,path);
          assert.ok(Object.is(args[0],args[1]),path);
          ++same;
        } else {
          assert.equal(args[0],R,path);
          assert.equal(typeof args[1],"function",path);
          ++rejected;
        }
        return Reflect.apply(fn,self,args);
      },
    });
  }
  M.pow=new Proxy(M.pow,{
    apply(fn,self,args) {
      assert.equal(self,M,path);
      assert.deepEqual([...args],[2,15],path);
      assert.equal(powers++,arrays.size,path);
      const result=Reflect.apply(fn,self,args);
      assert.equal(result,32768,path);
      return result;
    },
  });
  // Observe apply itself so the monitor does not put an additional
  // 49,152-argument call on the JS stack.
  F.prototype.apply=new Proxy(F.prototype.apply,{
    apply(fn,self,args) {
      if (self!==S.fromCodePoint) return Reflect.apply(fn,self,args);
      assert.equal(args.length,2,path);
      const [thisArg,list]=args;
      assert.equal(thisArg,null,path);
      assert.equal(list,ctx.result,path);
      assert.equal(ctx.counter,-1,path);
      assert.ok(Array.isArray(list) && !arrays.has(list),path);
      assert.equal(list.length,count,path);
      arrays.add(list);
      assert.equal(arrays.size,powers,path);
      const point=powers===1 ? 0 : 0x10000;
      for (let i=0;i<count;++i) assert.ok(Object.hasOwn(list,i) && Object.is(list[i],point),path);
      const text=Reflect.apply(fn,self,args);
      assert.equal(text,(powers===1?"\0":"\ud800\udc00").repeat(count),path);
      return text;
    },
  });
  assert.equal(script.runInContext(ctx,{timeout:1800}),undefined,path);
  assert.deepEqual([powers,arrays.size,same,rejected],[2,2,18,11],path);
}
