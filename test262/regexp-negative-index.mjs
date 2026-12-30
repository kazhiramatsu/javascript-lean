import assert from "node:assert/strict";
import { Script } from "node:vm";
import { requirePower } from "./search-power.mjs";

const path = "test/staging/sm/RegExp/exec-lastIndex-negative.js";
export const negativeIndexSite = name => name === path;
export function negativeIndexMetadata(row,profile) {
  assert.equal(row.path,path);
  assert.equal(profile,"regExpNegativeIndex",path);
  assert.equal(row.sha256,"cfe45f52aba8bf51ca4582ba56ec09a932c997f45fae51cc1861928626132226",path);
  assert.deepEqual([row.phase,row.type,row.flags,row.features,row.includes,row.harness,row.modes],
    ["positive",null,[],[],[],["assert.js","sta.js"],["sloppy","strict"]],path);
}

export function requireIndexPowers(ctx) {
  requirePower(ctx,path);
  assert.equal(new Script("Math.pow(2,40)").runInContext(ctx,{timeout:1000}),1099511627776,path);
}

export function traceNegativeIndex(ctx,script) {
  requireIndexPowers(ctx);
  const powers = [32,32,32,40], offsets = [-1,-4294967296,-4294967297,-8589934592,-1099511627776,-Number.MAX_VALUE];
  const results = new Set();
  let power = 0, calls = 0, checks = 0;
  ctx.Math.pow = new Proxy(ctx.Math.pow,{
    apply(fn,self,args) {
      assert.equal(self,ctx.Math,path);
      assert.deepEqual([...args],[2,powers[power++]],path);
      const result = Reflect.apply(fn,self,args);
      assert.equal(result,args[1]===32 ? 4294967296 : 1099511627776,path);
      return result;
    }
  });
  ctx.RegExp.prototype.exec = new Proxy(ctx.RegExp.prototype.exec,{
    apply(fn,self,args) {
      assert.equal(self,ctx.pattern,path);
      assert.equal(power,powers.length,path);
      assert.equal(checks,4*calls,path);
      assert.equal(self.lastIndex,offsets[calls++],path);
      assert.deepEqual([...args],["AbcaBcabC"],path);
      const result = Reflect.apply(fn,self,args);
      assert.deepEqual([result.index,result.length,result[0],self.lastIndex],[0,1,"Abc",3],path);
      assert.ok(!results.has(result),path);
      results.add(result);
      return result;
    }
  });
  ctx.assert.sameValue = new Proxy(ctx.assert.sameValue,{
    apply(fn,self,args) {
      const expected = [0,1,"Abc",3][checks++%4];
      assert.equal(args[0],expected,path);
      assert.equal(args[1],expected,path);
      return Reflect.apply(fn,self,args);
    }
  });
  assert.equal(script.runInContext(ctx,{timeout:1100}),undefined,path);
  assert.deepEqual([power,calls,checks,results.size],[4,6,24,6],path);
  assert.deepEqual([...ctx.indices],offsets,path);
}
