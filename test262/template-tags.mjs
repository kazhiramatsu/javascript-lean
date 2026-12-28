import assert from "node:assert/strict";
import { makeObserver, noFailure } from "./try-flow.mjs";

import { expectData } from "./annex-eval-common.mjs";

import { select } from "./function-checked.mjs";

const cases = new Map([
  ["test/language/expressions/tagged-template/call-expression-argument-list-evaluation.js",{"sha256":"b51c4d8da4fbc8cb29f1bdf6eaa7cfb2392fc34a91db8d310d6c648b921d835d","kind":"factoryList","probes":9,"profile":"templateTags"}],
  ["test/language/expressions/tagged-template/call-expression-context-no-strict.js",{"sha256":"6ea69e63ae30daa620332cddb69562938301bded14b93134cc25fb7419849e0a","kind":"sloppy","probes":2,"profile":"templateTagsSloppy"}],
  ["test/language/expressions/tagged-template/call-expression-context-strict.js",{"sha256":"db73ca6da0eb728e7af9846ed1dfed54ea37ee629a473c38468fe7978dc68f26","kind":"strict","probes":2,"profile":"templateTagsStrict"}],
  ["test/language/expressions/tagged-template/member-expression-argument-list-evaluation.js",{"sha256":"de870214e2b07c65702325b7383943b9a72e062dcc0a492ad7e67659f998e00d","kind":"argumentList","probes":9,"profile":"templateTags"}],
  ["test/language/expressions/tagged-template/member-expression-context.js",{"sha256":"adffcf8577e5e4fac9bb79602053fb5afaca4f1f026ed03ef732ac8f842a455e","kind":"member","probes":1,"profile":"templateTags"}],
]);


function monitor(ctx,row,mode,spec) {
  const {path} = row;
  const clean = noFailure(ctx,path);
  const root = ctx.globalThis;
  const objectProto = ctx.Object.prototype;
  const functionProto = ctx.Function.prototype;
  const list = spec.kind === "factoryList" || spec.kind === "argumentList";
  const member = spec.kind === "member";
  if (!list && !member) assert.equal(mode,spec.kind,path);
  const names = list ? ["number","string","object","fn","calls"] :
    member ? ["obj","context"] : ["context","fn"];
  for (const name of names) assert.equal(name in ctx,false,path);
  const functions = [];
  let seen = 0;
  ctx.assert.sameValue = new Proxy(ctx.assert.sameValue,{
    apply(target,receiver,args) {
      assert.ok(seen < spec.probes,path);
      let expected;
      if (list) {
        assert.equal(ctx.calls,1,path);
        expected = [
          [1,1,"NoSubstitutionTemplate arguments length"],
          [1,1,"NoSubstitutionTemplate function invocation"],
          [5,5],["str","str"],[ctx.object,ctx.object],[ctx.fn,ctx.fn],
          ["result","result"],[6,6,"TemplateHead arguments length"],
          [1,1,"TemplateHead function invocation"]
        ][seen];
      } else {
        const value = member ? ctx.obj : (mode === "strict" ? undefined : root);
        assert.equal(ctx.context,value,path);
        expected = [value,value];
        if (!member) functions.push(ctx.fn);
      }
      seen++;
      assert.equal(args.length,expected.length,path);
      expected.forEach((value,i)=>assert.equal(args[i],value,path));
      const result = Reflect.apply(target,receiver,args);
      assert.equal(result,undefined,path);
      return result;
    }
  });
  return result => {
    assert.equal(result,undefined,path);
    assert.equal(seen,spec.probes,path);
    clean();
    for (const name of names) expectData(path,ctx,name,ctx[name],true,true,false);
    if (list) {
      assert.equal(ctx.number,5,path);
      assert.equal(ctx.string,"str",path);
      assert.equal(ctx.calls,1,path);
      assert.equal(typeof ctx.fn,"function",path);
      assert.equal(Object.getPrototypeOf(ctx.object),objectProto,path);
      assert.equal(Object.getPrototypeOf(ctx.fn),functionProto,path);
      assert.equal(Reflect.ownKeys(ctx.object).length,0,path);
      assert.notEqual(ctx.fn,ctx.object,path);
    } else if (member) {
      assert.equal(Object.getPrototypeOf(ctx.obj),objectProto,path);
      expectData(path,ctx.obj,"fn",ctx.obj.fn,true,true,true);
      assert.equal(typeof ctx.obj.fn,"function",path);
      assert.equal(Object.getPrototypeOf(ctx.obj.fn),functionProto,path);
      assert.equal(ctx.context,ctx.obj,path);
    } else {
      assert.notEqual(functions[0],functions[1],path);
      for (const fn of functions) {
        assert.equal(typeof fn,"function",path);
        assert.equal(Object.getPrototypeOf(fn),functionProto,path);
      }
      assert.equal(ctx.context,mode === "strict" ? undefined : root,path);
    }
  };
}

export const templateTags = makeObserver(select(cases,"templateTags"),monitor);
export const templateTagsSloppy = makeObserver(select(cases,"templateTagsSloppy"),monitor);
export const templateTagsStrict = makeObserver(select(cases,"templateTagsStrict"),monitor);
