import assert from "node:assert/strict";
import { bindings, makeObserver, noFailure, sameChecks } from "./try-flow.mjs";

import { Script } from "node:vm";
import { expectData } from "./annex-eval-common.mjs";

const cases = new Map([
  ["test/language/expressions/optional-chaining/optional-call-preserves-this.js",{"sha256":"e62500065fc7ddabffdf446723a8ae42a723202e0a8611dd7d73646187281b03","kind":"receiver","probes":6}],
  ["test/language/expressions/optional-chaining/optional-chain-expression-optional-expression.js",{"sha256":"b009e6840a60e442d1b99c1117b14ce7f76c2db2208be692e0a192e885706a18","kind":"computed","probes":3}],
  ["test/language/expressions/optional-chaining/optional-expression.js",{"sha256":"819d4fca788904eb87ccfe69028378f66a25dd0c498a9e39deb240022db02a98","kind":"nested","probes":2}],
  ["test/language/expressions/optional-chaining/runtime-semantics-evaluation.js",{"sha256":"1d3c338c8ad5d75fe736306a380992ea07ca64a0002ec0f5469c6d21162c2519","kind":"absent","probes":4}],
  ["test/language/expressions/optional-chaining/short-circuiting.js",{"sha256":"7eb89d90bd1ff6d17d7c2109aae56bb4de3ffdd3893edd5f761c1ce2df0d0b4a","kind":"increment","probes":1}],
]);


const names = ["a","b","c","d","x","obj","fn","nul","undf"];
const snapshot = {
  receiver:new Script("[a]"),
  computed:new Script("[a,b,c,d]"),
  nested:new Script("[obj,fn]"),
  absent:new Script("[nul,undf]"),
  increment:new Script("[a,x]")
};
const checks = {
  receiver:Array(6).fill([42,42]),
  computed:[[undefined,undefined],[11,11],[22,22]],
  nested:[[22,22],[undefined,undefined]],
  absent:Array(4).fill([undefined,undefined]),
  increment:[[1,1]]
};

function monitor(ctx,row,mode,spec) {
  const {path} = row;
  const {kind,probes} = spec;
  const obj = ctx.Object.prototype;
  const fn = ctx.Function.prototype;
  const array = ctx.Array.prototype;
  for (const k of names) assert.equal(k in ctx,false,path);
  assert.equal(checks[kind].length,probes,path);
  const compared = sameChecks(ctx,path,checks[kind]);
  const clean = noFailure(ctx,path);
  const field = (o,name,v) => expectData(path,o,name,v,true,true,true);
  return output => {
    assert.equal(output,undefined,path);
    compared();
    clean();
    const values = snapshot[kind].runInContext(ctx,{timeout:1000});
    bindings(ctx,path,names,kind === "nested" ? new Map([["fn",values[1]]]) : new Map());
    switch (kind) {
      case "receiver": {
        const [a] = values;
        assert.equal(Object.getPrototypeOf(a),obj,path);
        assert.equal(Object.getPrototypeOf(a._b),obj,path);
        assert.notEqual(a,a._b,path);
        field(a,"b",a.b);
        field(a,"_b",a._b);
        field(a._b,"c",42);
        assert.equal(Object.getPrototypeOf(a.b),fn,path);
        assert.equal(a.b.name,"b",path);
        assert.equal(a.b.length,0,path);
        assert.equal(Object.hasOwn(a.b,"prototype"),false,path);
        break;
      }
      case "computed": {
        const [a,b,c,d] = values;
        assert.equal(a,undefined,path);
        assert.equal(Object.getPrototypeOf(b),obj,path);
        assert.equal(Object.getPrototypeOf(c),obj,path);
        assert.equal(Object.getPrototypeOf(d),array,path);
        assert.ok(Array.isArray(d),path);
        assert.notEqual(b,c,path);
        field(b,"e",0);
        field(c,"undefined",11);
        field(d,"0",22);
        expectData(path,d,"length",1,true,false,false);
        break;
      }
      case "nested": {
        const [outer,f] = values;
        assert.equal(Object.getPrototypeOf(outer),obj,path);
        field(outer,"a",outer.a);
        field(outer.a,"b",22);
        assert.equal(Object.getPrototypeOf(f),fn,path);
        assert.equal(f.name,"fn",path);
        assert.equal(f.length,0,path);
        assert.equal(f.prototype.constructor,f,path);
        break;
      }
      case "absent":
        assert.equal(values[0],null,path);
        assert.equal(values[1],undefined,path);
        break;
      case "increment":
        assert.equal(values[0],undefined,path);
        assert.equal(values[1],1,path);
        break;
      default: assert.fail(path);
    }
  };
}

export const chainFlow = makeObserver(cases,monitor);
