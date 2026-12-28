import assert from "node:assert/strict";
import { bindings, makeObserver, noFailure } from "./try-flow.mjs";

import { expectData } from "./annex-eval-common.mjs";

const cases = new Map([
  ["test/language/expressions/coalesce/abrupt-is-a-short-circuit.js",{"sha256":"fffb5e778025c8154acff645e5766777dedb1ac3e63f6a11de82bd625ed578dc","kind":"abrupt","probes":3}],
  ["test/language/expressions/coalesce/chainable-if-parenthesis-covered-logical-and.js",{"sha256":"b1338571e78b544c38f6d7e9dc8dbec12070bcad3b6b1c61cb7349cfffb213f7","kind":"and","probes":4}],
  ["test/language/expressions/coalesce/chainable-if-parenthesis-covered-logical-or.js",{"sha256":"03ff218a205d631c2e580e78695d377a01d2a30a6b277b3a87a2b802c8764e8c","kind":"or","probes":6}],
  ["test/language/expressions/coalesce/chainable-with-bitwise-and.js",{"sha256":"edc795aa9cfdea8f8ca1fd2ba101da07ce7d585e1d2f3e84e35826e5b49d6703","kind":"bitAnd","probes":4}],
  ["test/language/expressions/coalesce/chainable-with-bitwise-or.js",{"sha256":"39393e487ec2e5059a0c9b60ba03b46da70ac7bf12a0c001e19272297cf7db54","kind":"bitOr","probes":4}],
  ["test/language/expressions/coalesce/chainable-with-bitwise-xor.js",{"sha256":"5dd6b316e82106f8a726dd9ade0482fdd5d15c10473e8cd04f56349a4c859655","kind":"bitXor","probes":4}],
  ["test/language/expressions/coalesce/chainable.js",{"sha256":"7622256e5670f281c8669195ddc3085c61bc7d4343d76aeb1b87a6416f09c6aa","kind":"chain","probes":4}],
  ["test/language/expressions/coalesce/follows-null.js",{"sha256":"2ed314c110892feadee587f1101889c43552612d8b63117e817add625aac1dbc","kind":"nullish","probes":4}],
  ["test/language/expressions/coalesce/follows-undefined.js",{"sha256":"f98e6c6cbf9613658805edc574a0d3978dafb0fb57ecef5a3d64d33324aedbc0","kind":"absent","probes":4}],
  ["test/language/expressions/coalesce/short-circuit-number-0.js",{"sha256":"d690ff5d98ee2034f23fa6587f6c8863e5db8955fbf11c4e12e2f4e9415f25f1","kind":"zero","probes":11}],
  ["test/language/expressions/coalesce/short-circuit-number-42.js",{"sha256":"8bde92ffd370188c240b79b636dfbc324b0fa1f83a822ef0a7981a12c64fcdf5","kind":"number","probes":11}],
  ["test/language/expressions/coalesce/short-circuit-number-empty-string.js",{"sha256":"87d25a3a917432c4738efdbc16d7e88139cff16036a88ce54ed493240d184292","kind":"empty","probes":11}],
  ["test/language/expressions/coalesce/short-circuit-number-false.js",{"sha256":"224ea05d11ea94ceeb0c79ffa53381840333f82cd0178f7080f174248ebad9e6","kind":"false","probes":11}],
  ["test/language/expressions/coalesce/short-circuit-number-object.js",{"sha256":"b4a6779dcbec6e1375850b3e766dd0025f4de0f863688ca5477c327ada372d51","kind":"object","probes":11}],
  ["test/language/expressions/coalesce/short-circuit-number-string.js",{"sha256":"bb0092cf9692bb0b450313cd1f573941ad14592f2c15c469a5e9f5fa443a3690","kind":"string","probes":11}],
  ["test/language/expressions/coalesce/short-circuit-number-symbol.js",{"sha256":"561e927e80400b4f31fc244c347297221f3aa755a04e7209f110467552bd929c","kind":"symbol","probes":11}],
  ["test/language/expressions/coalesce/short-circuit-number-true.js",{"sha256":"c85343805943828b3bfa8bbebb1abe64fa4e34006ce86b22ee685b6bacde9b8b","kind":"true","probes":11}],
  ["test/language/expressions/coalesce/short-circuit-prevents-evaluation.js",{"sha256":"90371a54d566a374edc649ab76b89ceb4575a67e1e9a0d4bfa2d9bfa5bb1bb28","kind":"skipped","probes":4}],
  ["test/language/expressions/conditional/coalesce-expr-ternary.js",{"sha256":"64137c795b50b95887af5b373b836bebfbae3a449faf882d715520209c29aff6","kind":"conditional","probes":12}],
  ["test/language/expressions/conditional/symbol-conditional-evaluation.js",{"sha256":"d67b8d993bd26c3a2462b87fe339b86491789c21f8ae09d07d0d3f4a8926e224","kind":"inverted","probes":2}],
]);


// Keep the source's message spellings, including repeated and misleading
// labels. They are observed after the actual values have been calculated.
function expected(kind,ctx) {
  const all42 = msgs => msgs.map(m => [42,42,m]);
  switch (kind) {
    case "and": return all42(["(null ?? 41) && 42","null ?? (41 && 42)`",
      "(41 && 42) ?? null","41 && (null ?? 42)`"]);
    case "or": return all42(["(null ?? 42) || 43","null ?? (42 || 43)`",
      "(null || 42) ?? 43","null || (42 ?? 43)`","(42 || 43) ?? null","42 || (null ?? 43)"]);
    case "bitAnd":
    case "bitOr":
    case "bitXor": {
      const rhs = {bitAnd:"42 & 43",bitOr:"1 | 42",bitXor:"1 ^ 42"}[kind];
      const n = kind === "bitAnd" ? 42 : 43;
      return [n,n,false,true].map((v,i) =>
        [v,v,["null","null","false","true"][i] + " ?? " + rhs]);
    }
    case "chain": return all42(["null ?? undefined ?? 42","undefined ?? null ?? 42",
      "null ?? null ?? 42","null ?? null ?? 42"]);
    case "nullish":
    case "absent": return [42,undefined,null,false].map(v =>
      [v,v,(kind === "nullish" ? "null" : "undefined") + " ?? " + String(v)]);
    case "skipped": return [[42,42],[42,42],[42,42],[42,42]];
    case "conditional": {
      const msgs = ["undefined ?? true","null ?? true","undefined ?? false","null ?? false",
        "false ?? true","0 ?? true","1 ?? false","true ?? false","true ?? true",
        '"" ?? true',"Symbol() ?? false","object ?? false"];
      return [0,0,42,42,42,42,0,0,0,42,0,0].map((n,i) => [n,n,msgs[i]+" ? 0 : 42"]);
    }
    case "inverted": return [[1,1,"`sym ? 1 : 2` is `1`"],[2,2,"`!sym ? 1 : 2` is `2`"]];
    case "abrupt": return [];
    default: {
      const [k,v] = {zero:["0",0],number:["42",42],empty:["str",""],false:["false",false],
        object:["obj",ctx.obj],string:["str","undefined"],symbol:["s",ctx.s],true:["true",true]}[kind];
      const first = kind === "symbol" || kind === "true" ? "null" : "1";
      const lines = [k+" ?? "+first,k+" ?? null",k+" ?? undefined",k+" ?? null ?? undefined",
        k+" ?? undefined ?? null",k+" ?? null ?? null",k+" ?? null ?? null",
        "null ?? "+k+" ?? null","null ?? "+k+" ?? undefined",
        "undefined ?? "+k+" ?? null","undefined ?? "+k+" ?? undefined"];
      return lines.map(m => [v,v,m]);
    }
  }
}

function monitor(ctx,row,mode,spec) {
  const {path} = row;
  const {kind,probes} = spec;
  const names = ["x","s","str","sym","obj","poison","morePoison"];
  for (const n of names) assert.equal(n in ctx,false,path);
  const error = ctx.Test262Error;
  const functionProto = ctx.Function.prototype;
  const objectProto = ctx.Object.prototype;
  const clean = kind === "abrupt" ? () => {} : noFailure(ctx,path);
  const calls = [];
  const errors = new Set();
  const failures = ["undefined ?? poison() ?? morePoison();","null ?? poison() ?? morePoison();",
    "poison() ?? morePoison();"];
  ctx.assert.sameValue = new Proxy(ctx.assert.sameValue,{
    apply(fn,receiver,args) {
      assert.notEqual(kind,"abrupt",path);
      calls.push([...args]);
      const out = Reflect.apply(fn,receiver,args);
      assert.equal(out,undefined,path);
      return out;
    }
  });
  ctx.assert.throws = new Proxy(ctx.assert.throws,{
    apply(fn,receiver,args) {
      assert.equal(kind,"abrupt",path);
      assert.equal(args.length,3,path);
      assert.equal(args[0],error,path);
      assert.equal(args[2],failures[errors.size],path);
      assert.equal(typeof args[1],"function",path);
      let entered = 0;
      const callback = new Proxy(args[1],{
        apply(f,self,argv) {
          entered++;
          assert.equal(argv.length,0,path);
          try {
            return Reflect.apply(f,self,argv);
          } catch (thrown) {
            assert.equal(Object.getPrototypeOf(thrown),error.prototype,path);
            expectData(path,thrown,"message","poison handled",true,true,true);
            assert.equal(errors.has(thrown),false,path);
            errors.add(thrown);
            throw thrown;
          }
        }
      });
      const out = Reflect.apply(fn,receiver,[args[0],callback,args[2]]);
      assert.equal(entered,1,path);
      assert.equal(out,undefined,path);
      return out;
    }
  });
  return result => {
    clean();
    assert.equal(result,undefined,path);
    const want = expected(kind,ctx);
    assert.equal(calls.length,want.length,path);
    assert.equal(errors.size,kind === "abrupt" ? 3 : 0,path);
    assert.equal(calls.length+errors.size,probes,path);
    for (let i=0;i<calls.length;i++) {
      assert.equal(calls[i].length,want[i].length,path);
      for (let j=0;j<calls[i].length;j++) assert.equal(calls[i][j],want[i][j],path);
    }
    const seen = new Map();
    if (kind !== "inverted") {
      seen.set("x",kind === "abrupt" ? undefined : want.at(-1)[0]);
    }
    if (kind === "empty" || kind === "string") seen.set("str",kind === "empty" ? "" : "undefined");
    if (kind === "symbol" || kind === "inverted") {
      const k = kind === "symbol" ? "s" : "sym";
      assert.equal(typeof ctx[k],"symbol",path);
      assert.equal(ctx[k].description,undefined,path);
      seen.set(k,ctx[k]);
    }
    if (kind === "object") {
      const obj = ctx.obj;
      assert.equal(Object.getPrototypeOf(obj),objectProto,path);
      for (const k of ["toString","valueOf"]) {
        expectData(path,obj,k,obj[k],true,true,true);
        assert.equal(Object.getPrototypeOf(obj[k]),functionProto,path);
        assert.equal(obj[k].name,k,path);
        assert.equal(obj[k].length,0,path);
      }
      assert.notEqual(obj.toString,obj.valueOf,path);
      seen.set("obj",obj);
    }
    if (kind === "abrupt" || kind === "skipped") {
      const fns = kind === "abrupt" ? ["poison","morePoison"] : ["poison"];
      for (const n of fns) {
        assert.equal(Object.getPrototypeOf(ctx[n]),functionProto,path);
        assert.equal(ctx[n].name,n,path);
        assert.equal(ctx[n].length,0,path);
        seen.set(n,ctx[n]);
      }
    }
    bindings(ctx,path,names,seen);
  };
}

export const valueChoice = makeObserver(cases,monitor);
