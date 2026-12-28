import assert from "node:assert/strict";
import { Script } from "node:vm";
import { expectData } from "./annex-eval-common.mjs";
import { makeObserver,noFailure } from "./try-flow.mjs";

const cases = new Map([
  ["test/language/computed-property-names/basics/number.js",{sha256:"2ba271d8589ff0b50b51748ae3fc96adc52777af848de78b2db5f1efe0bab0e0",profile:"computedOrder",kind:"dataNumber",probes:5}],
  ["test/language/computed-property-names/basics/string.js",{sha256:"dc7a5e66894a82f4fb22937bcbddb85c6c2de4a49a44d2ec58df9e8c33548c38",profile:"computedOrder",kind:"dataString",probes:5}],
  ["test/language/computed-property-names/basics/symbol.js",{sha256:"174ef064fd813ecb7f1237770d58b9da505d5876281d88b289e8709bc63fee1b",profile:"computedOrder",kind:"dataSymbol",probes:6}],
  ["test/language/computed-property-names/class/method/generator.js",{sha256:"5f2422425100a0c14ef6f450b96f05081170b14b4d8298e6264e76c113ed01fe",profile:"computedOrder",kind:"instanceGenerator",probes:2}],
  ["test/language/computed-property-names/class/method/number.js",{sha256:"9fb4dc4712cf58adab395dd5925d18b9555ba46ca74ea874093a91307a2cd4a8",profile:"computedOrder",kind:"instanceNumber",probes:6}],
  ["test/language/computed-property-names/class/method/string.js",{sha256:"7e06182aac1acccf5f60bea8ca7f47df9ac281f47105fcb8e88d4ef455d4432b",profile:"computedOrder",kind:"instanceString",probes:6}],
  ["test/language/computed-property-names/class/method/symbol.js",{sha256:"97bb0d0672f0cac351b1b1d8a643a7fcc6905a572aa3e63b40c3efd0d1141616",profile:"computedOrder",kind:"instanceSymbol",probes:7}],
  ["test/language/computed-property-names/class/static/method-number-order.js",{sha256:"3b05fd4729ac5d7ea70f0f68a7599d773d8dcc0a410eaf52005de7e734c5d97a",profile:"computedOrder",kind:"staticNumberOrder",probes:1}],
  ["test/language/computed-property-names/class/static/method-number.js",{sha256:"e94b1568227addc9c0fda30ae0289cf8ee576c15b158f6659376c969317ec765",profile:"computedOrder",kind:"staticNumber",probes:5}],
  ["test/language/computed-property-names/class/static/method-string-order.js",{sha256:"0fce98e854e5e548ba5f08c2bb578e633e6da8b80b23f46f039e00ba556f0378",profile:"computedOrder",kind:"staticStringOrder",probes:1}],
  ["test/language/computed-property-names/class/static/method-string.js",{sha256:"6f0c00e8ff41c2d12d0a1b4ae856ff47576b733a3da77e1796366fa0fb28b23a",profile:"computedOrder",kind:"staticString",probes:5}],
  ["test/language/computed-property-names/class/static/method-symbol-order.js",{sha256:"cd892872208c112f3345290bd32fe5e3610622e1dd2100b985c4d661da5cbcb1",profile:"computedOrder",kind:"staticSymbolOrder",probes:2}],
  ["test/language/computed-property-names/class/static/method-symbol.js",{sha256:"5a2c00865ee8662c141ed3c230a9d01dbe5b9f1ada94ac95dfa7f71c8890b4a0",profile:"computedOrder",kind:"staticSymbol",probes:5}],
  ["test/language/computed-property-names/object/method/generator.js",{sha256:"9ce72e8afaa2f6e0d5f3255d67aa20cd53eab25efe471a9a824f4341bce84097",profile:"computedOrder",kind:"objectGenerator",probes:1}],
  ["test/language/computed-property-names/object/method/number.js",{sha256:"bdeed63509804f1c433eeb0b3344c72003e538fbb47b0922863fe35038c5cb4e",profile:"computedOrder",kind:"objectNumber",probes:5}],
  ["test/language/computed-property-names/object/method/string.js",{sha256:"3ff593800c8598c8452b02da1a692889c278a750cd4257b2dfaabdc8f5c3fe23",profile:"computedOrder",kind:"objectString",probes:5}],
  ["test/language/computed-property-names/object/method/symbol.js",{sha256:"c7f76960fa53810339cc5f2dd38175881ebb6687ddef8ab91fdcdd6f0f542512",profile:"computedOrder",kind:"objectSymbol",probes:6}],
]);

function ordered(path,actual,want) {
  assert.equal(actual.length,want.length,path);
  for (let i=0;i<want.length;i++) assert.equal(actual[i],want[i],path);
}

function install(ctx,row,mode,{kind,probes}) {
  const {path} = row;
  const clean = noFailure(ctx,path);
  const fnProto = ctx.Function.prototype;
  const objProto = ctx.Object.prototype;
  const arrayProto = ctx.Array.prototype;
  const generatorProto = new Script("Object.getPrototypeOf(function*(){})").runInContext(ctx,{timeout:1000});
  const observed = [];
  const assertions = ctx.assert;
  for (const key of ["sameValue","compareArray"]) {
    assertions[key] = new Proxy(assertions[key],{
      apply(fn,self,args) {
        assert.equal(self,assertions,path);
        const array = key === "compareArray";
        assert.equal(args.length,array ? 2 : 3,path);
        if (!array) assert.equal(typeof args[2],"string",path);
        const data = args.slice(0,2).map(value => {
          if (!array) return value;
          assert.equal(Array.isArray(value),true,path);
          assert.equal(Object.getPrototypeOf(value),arrayProto,path);
          return [...value];
        });
        const answer = Reflect.apply(fn,self,args);
        assert.equal(answer,undefined,path);
        observed.push({array,data});
        return answer;
      }
    });
  }
  return result => {
    clean();
    assert.equal(result,undefined,path);
    const instance = kind.startsWith("instance");
    const statics = kind.startsWith("static");
    const literal = !instance && !statics;
    const sym = kind.includes("Symbol");
    const numeric = kind.includes("Number");
    const dormant = kind.endsWith("Generator");
    const onlyOrdering = kind.endsWith("Order");
    if (sym) {
      assert.equal(typeof ctx.sym1,"symbol",path);
      assert.equal(typeof ctx.sym2,"symbol",path);
      assert.notEqual(ctx.sym1,ctx.sym2,path);
    }
    if (!dormant && !statics) {
      assert.equal(typeof ctx.ID,"function",path);
      assert.equal(ctx.ID.length,1,path);
      assert.equal(ctx.ID.name,"ID",path);
    }
    const cls = literal ? null : new Script("C").runInContext(ctx,{timeout:1000});
    const obj = literal ? ctx.object : instance ? cls.prototype : cls;
    assert.equal(Object.getPrototypeOf(obj),statics ? fnProto : objProto,path);
    if (cls) {
      expectData(path,cls,"length",0,false,false,true);
      expectData(path,cls,"name","C",false,false,true);
      expectData(path,cls,"prototype",cls.prototype,false,false,false);
      expectData(path,cls.prototype,"constructor",cls,true,false,true);
    }
    const sourceKeys = dormant ? ["a"] : ["a",sym ? ctx.sym1 : numeric ? "1" : "b","c",sym ? ctx.sym2 : numeric ? "2" : "d"];
    const names = [...(numeric ? ["1","2"] : []),...(statics ? ["length","name","prototype"] : instance ? ["constructor"] : []),
      ...(dormant ? ["a"] : numeric || sym ? ["a","c"] : ["a","b","c","d"])];
    const symbols = sym ? [ctx.sym1,ctx.sym2] : [];
    ordered(path,Reflect.ownKeys(obj),[...names,...symbols]);
    ordered(path,Object.keys(obj),literal ? names : []);
    const wanted = [];
    for (const [i,key] of sourceKeys.entries()) {
      const v = Object.getOwnPropertyDescriptor(obj,key).value;
      const text = "ABCD"[i];
      expectData(path,obj,key,v,true,literal,true);
      if (kind.startsWith("data")) assert.equal(v,text,path);
      else {
        assert.equal(typeof v,"function",path);
        assert.equal(Object.getPrototypeOf(v),dormant ? generatorProto : fnProto,path);
        assert.equal(v.length,0,path);
      }
      if (!dormant && !onlyOrdering) wanted.push(text);
    }
    if (instance) wanted.push(0);
    if (statics && !onlyOrdering) wanted.push([]);
    else {
      wanted.push(names);
      if (sym) wanted.push(symbols);
    }
    assert.equal(observed.length,probes,path);
    assert.equal(wanted.length,probes,path);
    for (const [i,{array,data}] of observed.entries()) {
      assert.equal(array,Array.isArray(wanted[i]),path);
      for (const v of data) {
        if (array) ordered(path,v,wanted[i]);
        else assert.equal(v,wanted[i],path);
      }
    }
  };
}

export const computedOrder = makeObserver(cases,install);
