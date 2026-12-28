import { createHash } from "node:crypto";
import assert from "node:assert/strict";
import { bindings, makeObserver, noFailure } from "./try-flow.mjs";

const cases = new Map([
  ["test/language/statements/with/12.10.1-13-s.js",{"sha256":"a524ff6350c204eb82cfa3d02c1fa6b91aa010d7ce8683e100db48b08e50d94c","kind":"block","profile":"withStatement","probes":0}],
  ["test/language/statements/with/let-block-with-newline.js",{"sha256":"8512c63aea09a2efba3f229854d90641db3d280423712f59b4bd459c8d0b646a","kind":"asiBlock","profile":"withStatement","probes":0}],
  ["test/language/statements/with/let-identifier-with-newline.js",{"sha256":"141caf9d7bfe7aa2d13034cf07d1764d190d8c20865719211428db63eb5a4f65","kind":"asiAssign","profile":"withStatement","probes":0}],
  ["test/language/statements/with/12.10.1-4-s.js",{"sha256":"9bf81a852697a3871dfda0ea56af407694b4bede3148e32530473acdb664674d","kind":"direct","profile":"withConstructorRejected","probes":1}],
  ["test/language/statements/with/12.10.1-8-s.js",{"sha256":"a07b0fcff0dcc7b70bec0dd16e71e6a00b089bfab44dccab2a47169ca581302e","kind":"nested","profile":"withConstructorRejected","probes":1}],
  ["test/language/statements/with/12.10.1-5-s.js",{"sha256":"8f1deffa657d1f507ae25f2e9fb7e361339abdfef901763c34e4a196d8ce2f26","kind":"literal","profile":"withConstructorStrict","probes":0}],
]);

const helpers = new Map([
  ["assert.js","206e274ca325eb8a652e3911c3fbd090e2480d11ed7579dc17a5d17a2360ed48"],
  ["sta.js","1930c54af79455c484799f43e9a28e2b2f15c40d0917c9941ca54e26db243f35"],
]);
const generated = new Set(["withConstructorStrict","withConstructorRejected"]);
const sameList = (a,b) => Array.isArray(a) && a.length === b.length &&
  b.every((x,i) => a[i] === x);

// The caller has verified the source bytes against row.sha256 in
// forOfPlan. This predicate alone never authorizes string compilation.
export function permitsEval(row,profile) {
  const spec = cases.get(row.path);
  const modes = profile === "withConstructorStrict" ? ["strict"] : ["sloppy"];
  const flags = profile === "withConstructorStrict" ? ["onlyStrict"] : ["noStrict"];
  return generated.has(profile) && spec?.profile === profile &&
    spec.sha256 === row.sha256 && row.phase === "positive" && row.type === null &&
    sameList(row.flags,flags) && sameList(row.modes,modes) && sameList(row.includes,[]) &&
    sameList(row.harness,[...helpers.keys()]);
}

export function verifyEval(row,profile,harness) {
  if (!generated.has(profile)) return false;
  assert.ok(permitsEval(row,profile),row.path);
  for (const [name,digest] of helpers) {
    assert.equal(createHash("sha256").update(harness.get(name)).digest("hex"),digest,name);
  }
  return true;
}

function data(obj,name,value,flags,path) {
  const d = Object.getOwnPropertyDescriptor(obj,name);
  assert.ok(d && Object.hasOwn(d,"value"),path);
  assert.equal(d.value,value,path);
  assert.equal(d.writable,flags[0],path);
  assert.equal(d.enumerable,flags[1],path);
  assert.equal(d.configurable,flags[2],path);
}

function monitor(ctx,row,mode,spec) {
  const {path} = row;
  const {kind,probes,profile} = spec;
  assert.equal(permitsEval(row,profile),profile !== "withStatement",path);
  assert.equal(mode,profile === "withConstructorStrict" ? "strict" : "sloppy",path);
  const intrinsic = ctx.eval;
  const functionConstructor = ctx.Function;
  const functionProto = functionConstructor.prototype;
  const error = ctx.SyntaxError;
  const errorProto = error.prototype;
  const globalNames = ["f","f1","o","let","x"];
  const hidden = [true,false,true];
  assert.equal(typeof intrinsic,"function",path);
  data(ctx,"eval",intrinsic,hidden,path);
  bindings(ctx,path,[...globalNames,"arguments"],new Map());
  const clean = noFailure(ctx,path);
  let assertions = 0, calls = 0, caught = 0;
  ctx.assert.throws = new Proxy(ctx.assert.throws,{
    apply(fn,receiver,args) {
      assert.equal(++assertions,probes,path);
      assert.equal(args.length,2,path);
      assert.equal(args[0],error,path);
      assert.equal(typeof args[1],"function",path);
      const callback = new Proxy(args[1],{
        apply(body,self,params) {
          assert.equal(++calls,probes,path);
          assert.equal(params.length,0,path);
          try {
            return Reflect.apply(body,self,params);
          } catch (reason) {
            assert.equal(++caught,probes,path);
            assert.equal(Object.getPrototypeOf(reason),errorProto,path);
            assert.equal(reason.constructor,error,path);
            throw reason;
          }
        }
      });
      const out = Reflect.apply(fn,receiver,[error,callback]);
      assert.equal(out,undefined,path);
      return out;
    }
  });
  function callable(f,name) {
    assert.equal(typeof f,"function",path);
    assert.equal(Object.getPrototypeOf(f),functionProto,path);
    data(f,"name",name,[false,false,true],path);
    data(f,"length",0,[false,false,true],path);
    assert.notEqual(f,intrinsic,path);
    assert.notEqual(f,functionConstructor,path);
  }
  return result => {
    clean();
    assert.equal(assertions,probes,path);
    assert.equal(calls,probes,path);
    assert.equal(caught,probes,path);
    assert.equal(ctx.Function,functionConstructor,path);
    assert.equal(ctx.SyntaxError,error,path);
    bindings(ctx,path,[...globalNames,"arguments"],new Map());
    data(ctx,"eval",intrinsic,hidden,path);
    if (kind === "literal") callable(result,"anonymous");
    else assert.equal(result,kind === "block" ? "use strict" : undefined,path);
  };
}

const select = profile => makeObserver(new Map(
  [...cases].filter(([,spec]) => spec.profile === profile)
),monitor);

export const withStatement = select("withStatement");
export const withConstructorStrict = select("withConstructorStrict");
export const withConstructorRejected = select("withConstructorRejected");
