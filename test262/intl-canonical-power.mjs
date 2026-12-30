import assert from "node:assert/strict";
import { pinned, scripts } from "./function-checked.mjs";

const path = "test/intl402/Intl/getCanonicalLocales/overriden-arg-length.js";
const spec = {profile:"intlCanonicalPower",sha256:"f3e35046b2acb6886ec8e93b5c302235395f7e930f0cf4bbf76de70884ae512f"};
const helpers = new Map([...scripts,
  ["compareArray.js","3330423fe116cd96db70077d194471319ae9767ba1c8e2f73d7c133c5204509d"],
]);
const { verifyEval, requireSource, trace } = pinned(
  new Map([[path,spec]]),
  new Map([[spec.profile,{modes:["sloppy","strict"],flags:[],includes:["compareArray.js"]}]]),
  helpers,
);

export function validateIntlCanonicalPower(row,profile) {
  assert.equal(row.path,path);
  assert.equal(profile,spec.profile,path);
  assert.equal(row.sha256,spec.sha256,path);
  assert.deepEqual([row.phase,row.type,row.flags,row.modes,row.features,row.includes,row.harness],
    ["positive",null,[],["sloppy","strict"],["Symbol"],["compareArray.js"],[...helpers.keys()]],path);
}

function checkArray(ctx,v,xs) {
  assert.equal(Object.getPrototypeOf(v),ctx.Array.prototype,path);
  assert.deepEqual(Array.from(v),xs,path);
  assert.deepEqual(Reflect.ownKeys(v),[...xs.keys()].map(String).concat("length"),path);
}

function capture(ctx,watch) {
  let powers = 0, calls = 0, last;
  const seen = new Set();
  if (watch) {
    const pow = ctx.Math.pow;
    ctx.Math.pow = function (...args) {
      assert.equal(this,ctx.Math,path);
      assert.equal(calls,5,path);
      assert.deepEqual(args,[2,32],path);
      powers++;
      const value = Reflect.apply(pow,this,args);
      assert.equal(value,4294967296,path);
      return value;
    };
    const canonical = ctx.Intl.getCanonicalLocales;
    ctx.Intl.getCanonicalLocales = function (...args) {
      assert.equal(this,ctx.Intl,path);
      assert.equal(args.length,1,path);
      const [source] = args;
      assert.equal(seen.has(source),false,path);
      seen.add(source);
      assert.equal(Object.getPrototypeOf(source),ctx.Object.prototype,path);
      const row = calls++;
      assert.ok(row < 7,path);
      const reads = [];
      let length, escaped, thrown, output;
      const target = new Proxy(source,{
        get(o,k) {
          reads.push("get " + String(k));
          // Keep the accessor receiver identical to the source object.
          try {
            const v = Reflect.get(o,k,o);
            if (k === "length") length = v;
            return v;
          } catch (error) {
            escaped = error;
            throw error;
          }
        },
        has(o,k) {
          reads.push("has " + String(k));
          return Reflect.has(o,k);
        },
      });
      try {
        output = Reflect.apply(canonical,this,[target]);
      } catch (err) {
        thrown = err;
      }
      const one = row === 1 || row === 2;
      assert.deepEqual(reads,one ? ["get length","has 0","get 0"] : ["get length"],path);
      if (row === 0) {
        assert.equal(Object.getPrototypeOf(escaped),ctx.Test262Error.prototype,path);
        assert.equal(thrown,escaped,path);
        throw thrown;
      }
      assert.equal(escaped,undefined,path);
      if (row === 3) {
        assert.equal(typeof length,"symbol",path);
        assert.equal(length.description,"1.8",path);
        assert.equal(Object.getPrototypeOf(thrown),ctx.TypeError.prototype,path);
        throw thrown;
      }
      assert.equal(thrown,undefined,path);
      assert.equal(length,[undefined,"1",1.3,undefined,-Infinity,-4294967295,0][row],path);
      checkArray(ctx,output,one ? ["en-US"] : []);
      last = output;
      return output;
    };
  }
  return result => {
    assert.equal(result,undefined,path);
    assert.equal(ctx.count,1,path);
    checkArray(ctx,ctx.locales,[]);
    if (watch) {
      assert.equal(powers,1,path);
      assert.equal(calls,7,path);
      assert.equal(ctx.locales,last,path);
    }
  };
}

export function observeIntlCanonicalPower({row,source,profile},harness) {
  validateIntlCanonicalPower(row,profile);
  assert.equal(verifyEval(row,profile,harness),false,path);
  requireSource(row,spec,source);
  for (const mode of row.modes) {
    trace(row,mode,spec,source,ctx => capture(ctx,false));
    trace(row,mode,spec,source,ctx => capture(ctx,true));
  }
  return row.modes.length;
}
