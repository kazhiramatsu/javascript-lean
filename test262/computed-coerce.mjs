import assert from "node:assert/strict";
import { Script } from "node:vm";
import { expectData } from "./annex-eval-common.mjs";
import { makeObserver,noFailure } from "./try-flow.mjs";

const cases = new Map([
  ["test/language/computed-property-names/to-name-side-effects/class.js",{sha256:"2d5e936010a32fb77e4de6ddcce8fd83a18c324f3830e1ff454b73de88c9d427",profile:"computedCoerce",kind:"classString",probes:9}],
  ["test/language/computed-property-names/to-name-side-effects/numbers-class.js",{sha256:"17e4e5e830ac677146f5308323e3f7a0ae2ef4a0923f4937ae0baefc48860f28",profile:"computedCoerce",kind:"classNumber",probes:9}],
  ["test/language/computed-property-names/to-name-side-effects/numbers-object.js",{sha256:"bd6e21a88e6166ee45d85b97a1b3b6d5e0a115374d62e4d559c358942b8bd42d",profile:"computedCoerce",kind:"literalNumber",probes:8}],
  ["test/language/computed-property-names/to-name-side-effects/object.js",{sha256:"e52b17d2c853a72bac9aafd197958cdda4158e3de2d2beff6067183b9ac0a797",profile:"computedCoerce",kind:"literalString",probes:8}],
]);

function array(path,list,expected) {
  assert.equal(Array.isArray(list),true,path);
  assert.equal(list.length,expected.length,path);
  for (let i=0;i<expected.length;i++) assert.equal(list[i],expected[i],path);
}

function install(ctx,row,mode,{kind,probes}) {
  const {path} = row;
  const clean = noFailure(ctx,path);
  const fnProto = ctx.Function.prototype;
  const cls = kind.startsWith("class");
  const numeric = kind.endsWith("Number");
  const names = [...(numeric ? ["1","2"] : []),...(cls ? ["constructor"] : []),...(numeric ? ["a","c"] : ["a","b","c","d"])];
  const wanted = [...(cls ? [[0],[1]] : [0,1]),2,"A","B","C","D",...(cls ? [0] : []),names];
  const array1 = numeric ? "key1vof" : "key1ToString";
  const array2 = numeric ? "key2vof" : "key2ToString";
  let helper = false, compared = 0, seen = 0;
  ctx.compareArray = new Proxy(ctx.compareArray,{
    apply(fn,self,args) {
      const result = Reflect.apply(fn,self,args);
      if (!helper) {
        assert.equal(cls,true,path);
        assert.equal(++compared,1,path);
        assert.equal(args.length,2,path);
        array(path,args[0],names);
        array(path,args[1],names);
        assert.equal(result,true,path);
      }
      return result;
    }
  });
  ctx.assert = new Proxy(ctx.assert,{
    apply(fn,self,args) {
      assert.equal(cls,true,path);
      assert.equal(compared,1,path);
      assert.equal(++seen,probes,path);
      assert.equal(ctx.counter,2,path);
      assert.equal(args.length,2,path);
      assert.equal(args[0],true,path);
      assert.equal(typeof args[1],"string",path);
      return Reflect.apply(fn,self,args);
    }
  });
  for (const name of ["sameValue","compareArray"]) {
    ctx.assert[name] = new Proxy(ctx.assert[name],{
      apply(fn,self,args) {
        const i = seen++;
        assert.ok(i<probes,path);
        const expected = wanted[i];
        const list = name === "compareArray";
        assert.equal(list,Array.isArray(expected),path);
        assert.equal(ctx.counter,!cls && i===0 ? 1 : 2,path);
        assert.equal(args.length,!cls && list ? 2 : 3,path);
        if (list) {
          array(path,args[0],expected);
          array(path,args[1],expected);
          if (cls) assert.equal(args[0],i===0 ? ctx[array1] : ctx[array2],path);
        } else {
          assert.equal(args[0],expected,path);
          assert.equal(args[1],expected,path);
        }
        helper = list;
        const result = Reflect.apply(fn,self,args);
        helper = false;
        assert.equal(result,undefined,path);
        return result;
      }
    });
  }
  return result => {
    clean();
    assert.equal(result,undefined,path);
    assert.equal(seen,probes,path);
    assert.equal(compared,Number(cls),path);
    assert.equal(wanted.length,probes,path);
    assert.equal(ctx.counter,2,path);
    if (cls) {
      assert.notEqual(ctx[array1],ctx[array2],path);
      array(path,ctx[array1],[0]);
      array(path,ctx[array2],[1]);
    }
    assert.notEqual(ctx.key1,ctx.key2,path);
    const method = numeric ? "valueOf" : "toString";
    for (const key of [ctx.key1,ctx.key2]) {
      assert.equal(Symbol.toPrimitive in key,false,path);
      if (numeric) expectData(path,key,"toString",null,true,true,true);
      const fn = Object.getOwnPropertyDescriptor(key,method).value;
      expectData(path,key,method,fn,true,true,true);
      assert.equal(Object.getPrototypeOf(fn),fnProto,path);
      assert.equal(fn.length,0,path);
    }
    const target = cls ? new Script("C.prototype").runInContext(ctx,{timeout:1000}) : ctx.object;
    array(path,Reflect.ownKeys(target),names);
    array(path,Object.keys(target),cls ? [] : names);
  };
}

export const computedCoerce = makeObserver(cases,install);
