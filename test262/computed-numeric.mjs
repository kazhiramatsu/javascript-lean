import assert from "node:assert/strict";
import { expectData } from "./annex-eval-common.mjs";
import { makeObserver,noFailure } from "./try-flow.mjs";

const cases = new Map([
  ["test/language/computed-property-names/object/property/number-duplicates.js",{sha256:"66cf75f721807dbae2af9ca145ff7a350229992e3357f76603fbb2ce6dc6b4ec",profile:"computedNumeric",kind:"numeric",probes:7}],
]);

const names = ["1.2","1e+55","0.000001","0","Infinity","-Infinity","NaN"];
const ordered = ["0","1.2","1e+55","0.000001","Infinity","-Infinity","NaN"];

function install(ctx,row,mode,{probes}) {
  const {path} = row;
  const clean = noFailure(ctx,path);
  const proto = ctx.Object.prototype;
  let checks = 0;
  ctx.assert.sameValue = new Proxy(ctx.assert.sameValue,{
    apply(fn,self,args) {
      const i = checks++;
      assert.ok(i<probes,path);
      assert.equal(args.length,3,path);
      assert.equal(args[0],"ABCDEFG"[i],path);
      assert.equal(args[1],args[0],path);
      assert.equal(typeof args[2],"string",path);
      expectData(path,ctx.object,names[i],args[0],true,true,true);
      const result = Reflect.apply(fn,self,args);
      assert.equal(result,undefined,path);
      return result;
    }
  });
  return result => {
    clean();
    assert.equal(result,undefined,path);
    assert.equal(checks,probes,path);
    assert.equal(Object.getPrototypeOf(ctx.object),proto,path);
    const actual = Reflect.ownKeys(ctx.object);
    assert.equal(actual.length,ordered.length,path);
    for (const [i,name] of ordered.entries()) assert.equal(actual[i],name,path);
    assert.equal(Object.hasOwn(ctx.object,"-0"),false,path);
    assert.equal(Object.hasOwn(ctx.object,"1e55"),false,path);
    assert.equal(Object.hasOwn(ctx.object,"1e-6"),false,path);
  };
}

export const computedNumeric = makeObserver(cases,install);
