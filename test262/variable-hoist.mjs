import { createHash } from "node:crypto";
import assert from "node:assert/strict";
import { bindings, counters, instrument, makeObserver, noFailure } from "./try-flow.mjs";

const cases = new Map([
  ["test/language/statements/variable/S12.2_A10.js",{"sha256":"9f788608319905f9a62ca7a857ac7b640552e2377a890e1532de7fe9a2e5b5c8","kind":"header","names":["__ind"],"probes":0}],
  ["test/language/statements/variable/S12.2_A12.js",{"sha256":"76294e3cfe458091afa52c3fbd68ecb29749b1999710bd01ff9b5f4060ebc0f9","kind":"once","names":["x"],"probes":0}],
  ["test/language/statements/variable/S12.2_A6_T1.js",{"sha256":"cee2a6e10e6b61587c8c0d4574d22ef361a34e34aebdc6e6d889869463e6e4b9","kind":"pair","names":["intry__var","incatch__var"],"probes":0}],
  ["test/language/statements/variable/S12.2_A6_T2.js",{"sha256":"2b977cca129ab94d7fa0e8c0680b73ddcc569e8722dc20d49ef5d8b7f05221b7","kind":"nested","names":["intry__intry__var","intry__incatch__var","incatch__intry__var","incatch__incatch__var"],"probes":0}],
  ["test/language/statements/variable/S12.2_A7.js",{"sha256":"952221e302ba4ff73eb5abb11c06a585844c7adf34bbcde677b62642b3e6d7e3","kind":"after","names":["infor_var"],"probes":0}],
  ["test/language/statements/variable/S12.2_A5.js",{"sha256":"5f7761d8ad6c3078462540b714920aa7b1d97de8e31e0dc090d52e54bf813c56","kind":"eval","names":["x"],"probes":1}],
]);

const helpers = new Map([
  ["assert.js","206e274ca325eb8a652e3911c3fbd090e2480d11ed7579dc17a5d17a2360ed48"],
  ["sta.js","1930c54af79455c484799f43e9a28e2b2f15c40d0917c9941ca54e26db243f35"],
]);

export function permitsEval(row,profile) {
  const spec = cases.get(row.path);
  return profile === "variableHoistEval" && spec?.kind === "eval" &&
    spec.sha256 === row.sha256;
}

export function verifyEval(row,profile,harness) {
  if (profile !== "variableHoistEval") return false;
  assert.ok(permitsEval(row,profile),row.path);
  assert.deepEqual(row.flags,["noStrict"],row.path);
  assert.deepEqual(row.modes,["sloppy"],row.path);
  assert.deepEqual(row.includes,[],row.path);
  assert.deepEqual(row.harness,[...helpers.keys()],row.path);
  for (const [name,digest] of helpers) {
    assert.equal(createHash("sha256").update(harness.get(name)).digest("hex"),digest,name);
  }
  return true;
}

export const variableHoist = makeObserver(
  new Map([...cases].filter(([,spec]) => spec.kind !== "eval")),
  (ctx,row,mode,spec,source) => {
    const {path} = row;
    const clean = noFailure(ctx,path);
    for (const name of spec.names) assert.equal(name in ctx,false,path);
    return value => {
      assert.equal(value,undefined,path);
      clean();
      bindings(ctx,path,spec.names,new Map(spec.names.map(name => [name,undefined])));
      assert.equal(Object.hasOwn(ctx,"e"),false,path);
      // Replacing the original data properties would invalidate the
      // declaration test. Run access observations in a private realm only.
      instrument(row,mode,spec,source,other => {
        const events = spec.names.flatMap(name => [
          ["get",name,undefined], ["set",name,undefined],
        ]);
        const complete = counters(other,path,spec.names,events);
        return out => {
          assert.equal(out,undefined,path);
          complete();
        };
      });
    };
  }
);

export const variableHoistEval = makeObserver(
  new Map([...cases].filter(([,spec]) => spec.kind === "eval")),
  (ctx,row,mode,spec) => {
    const {path} = row;
    const [name] = spec.names;
    const clean = noFailure(ctx,path);
    const ref = ctx.ReferenceError;
    const proto = ref.prototype;
    const intrinsic = ctx.eval;
    assert.equal(mode,"sloppy",path);
    assert.ok(permitsEval(row,"variableHoistEval"),path);
    assert.equal(name in ctx,false,path);
    let claims = 0, calls = 0, throws = 0;
    ctx.assert.throws = new Proxy(ctx.assert.throws,{
      apply(fn,self,args) {
        assert.equal(++claims,1,path);
        assert.equal(args.length,2,path);
        assert.equal(args[0],ref,path);
        assert.equal(typeof args[1],"function",path);
        assert.equal(name in ctx,false,path);
        const body = new Proxy(args[1],{
          apply(cb,receiver,params) {
            assert.equal(++calls,1,path);
            assert.equal(params.length,0,path);
            try {
              return Reflect.apply(cb,receiver,params);
            } catch (e) {
              assert.equal(++throws,1,path);
              assert.equal(e.constructor,ref,path);
              assert.equal(Object.getPrototypeOf(e),proto,path);
              assert.equal(name in ctx,false,path);
              throw e;
            }
          },
        });
        const value = Reflect.apply(fn,self,[ref,body]);
        assert.equal(value,undefined,path);
        assert.equal(name in ctx,false,path);
        return value;
      },
    });
    return value => {
      assert.equal(value,undefined,path);
      assert.equal(ctx.eval,intrinsic,path);
      clean();
      assert.equal(claims,1,path);
      assert.equal(calls,1,path);
      assert.equal(throws,1,path);
      const d = Object.getOwnPropertyDescriptor(ctx,name);
      assert.ok(d && Object.hasOwn(d,"value"),path);
      assert.equal(d.value,undefined,path);
      assert.equal(d.configurable,true,path);
      assert.equal(d.enumerable,true,path);
      assert.equal(d.writable,true,path);
      assert.equal(Object.hasOwn(ctx,"e"),false,path);
    };
  }
);
