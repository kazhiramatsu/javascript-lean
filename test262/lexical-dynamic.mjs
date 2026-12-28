import { createHash } from "node:crypto";
import assert from "node:assert/strict";
import { bindings, makeObserver, noFailure } from "./try-flow.mjs";

const cases = new Map([
  ["test/language/statements/variable/12.2.1-10-s.js",{"sha256":"4062cb95c2ebaf42ca9fbe5e0788d98e4e9b4b90092143119ed439de74aa39d7","kind":"indirectSetEval","profile":"lexicalDynamic","probes":0}],
  ["test/language/statements/variable/12.2.1-16-s.js",{"sha256":"7280df67664ad4eeb42f9392d1ef1b21deff6487e8fb92fb9e4b110638315fbb","kind":"madeArgs","profile":"lexicalDynamic","probes":0}],
  ["test/language/statements/variable/12.2.1-20-s.js",{"sha256":"e10339a4f5d5d65330494b5a4b10cbf678a7a6ad71947beb701737e8f5a65025","kind":"indirectVarArgs","profile":"lexicalDynamic","probes":0}],
  ["test/language/statements/variable/12.2.1-21-s.js",{"sha256":"efba0167efcc36dd0104c6d209edfba162806e0e6fc4e53ce0ba8eee2cca35d2","kind":"indirectSetArgs","profile":"lexicalDynamic","probes":0}],
  ["test/language/statements/variable/12.2.1-22-s.js",{"sha256":"3a45b4cc4c00d7447948b9a4765548dd61fa4af198518010e07d9967c761cd8c","kind":"strictSyntax","profile":"lexicalDynamic","probes":1}],
  ["test/language/statements/variable/12.2.1-5-s.js",{"sha256":"5e6e37a3af179c10d4b3abfa71acee662fbe444039870923bbb4f8cd74cacc34","kind":"madeEval","profile":"lexicalDynamic","probes":0}],
  ["test/language/statements/variable/12.2.1-9-s.js",{"sha256":"984badc49fad1459d7321ae279457d5fdeb91b2dce6355e0a3d0d44aef733ce9","kind":"indirectVarEval","profile":"lexicalDynamic","probes":0}],
  ["test/language/statements/variable/12.2.1-17-s.js",{"sha256":"36500112417971399138cf8addc39eb696d6c2fc9abcf074d2ba79ce68007dc4","kind":"calledArgs","profile":"lexicalDynamicStrict","probes":0}],
  ["test/language/statements/variable/12.2.1-6-s.js",{"sha256":"9b88f813a13eea62b014674511801f1ae14afda77d5b3f025aa5192baaf88deb","kind":"calledEval","profile":"lexicalDynamicStrict","probes":0}],
  ["test/language/statements/variable/12.2.1-11.js",{"sha256":"9b979d078208a2bc7748ad775857e235c6418178e3c205e469af48046170f574","kind":"directArgs","profile":"lexicalDirectSloppy","probes":0}],
  ["test/language/statements/variable/arguments-fn-non-strict.js",{"sha256":"4522ef6869ed4e0ba4731243835940856cc77d0c9bedb9d0c0089c4e98862fdc","kind":"dormant","profile":"lexicalNamesSloppy","probes":0}],
  ["test/language/statements/variable/arguments-non-strict.js",{"sha256":"d36604460013164ecab6f04fe8bb43169371f3613cca498ea76d1284e6e2b9a1","kind":"globalArgs","profile":"lexicalNamesSloppy","probes":0}],
  ["test/language/statements/variable/eval-non-strict.js",{"sha256":"800d227f5cf4279ddf560b5ab44473aeca9739c0fe97d366ac2ba04b57b90a8e","kind":"globalEval","profile":"lexicalNamesSloppy","probes":0}],
]);


const helpers = new Map([
  ["assert.js","206e274ca325eb8a652e3911c3fbd090e2480d11ed7579dc17a5d17a2360ed48"],
  ["sta.js","1930c54af79455c484799f43e9a28e2b2f15c40d0917c9941ca54e26db243f35"],
]);
const generated = new Set(["lexicalDynamic","lexicalDynamicStrict","lexicalDirectSloppy"]);
const sameList = (a,b) => Array.isArray(a) && a.length === b.length &&
  b.every((x,i) => a[i] === x);

// The caller has verified the source bytes against row.sha256 in
// forOfPlan. This predicate alone never authorizes string compilation.
export function permitsEval(row,profile) {
  const spec = cases.get(row.path);
  const modes = profile === "lexicalDynamic" ? ["sloppy","strict"] :
    profile === "lexicalDynamicStrict" ? ["strict"] : ["sloppy"];
  const flags = profile === "lexicalDynamic" ? [] :
    profile === "lexicalDynamicStrict" ? ["onlyStrict"] : ["noStrict"];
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
  assert.equal(permitsEval(row,profile),profile !== "lexicalNamesSloppy",path);
  const intrinsic = ctx.eval;
  const functionConstructor = ctx.Function;
  const functionProto = functionConstructor.prototype;
  const error = ctx.SyntaxError;
  const errorProto = error.prototype;
  const globalNames = ["f","testcase","s","indirectEval"];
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
    const expected = new Map();
    if (kind === "strictSyntax") expected.set("indirectEval",intrinsic);
    if (kind.startsWith("indirect")) expected.set("s",intrinsic);
    if (kind === "calledEval" || kind === "calledArgs" || kind === "dormant") {
      callable(ctx.f,kind === "dormant" ? "f" : "anonymous");
      expected.set("f",ctx.f);
    }
    if (kind === "directArgs") {
      callable(ctx.testcase,"testcase");
      expected.set("testcase",ctx.testcase);
    }
    bindings(ctx,path,globalNames,expected);
    data(ctx,"eval",kind === "indirectSetEval" || kind === "calledEval" ? 42 : intrinsic,
      hidden,path);
    if (kind === "indirectSetArgs" || kind === "indirectVarArgs" || kind === "globalArgs") {
      data(ctx,"arguments",kind === "indirectSetArgs" ? 42 : undefined,
        [true,true,kind !== "globalArgs"],path);
    } else {
      assert.equal(Object.hasOwn(ctx,"arguments"),false,path);
    }
    if (kind === "madeArgs" || kind === "madeEval") {
      callable(result,"anonymous");
    } else {
      assert.equal(result,kind === "indirectSetEval" || kind === "indirectSetArgs"
        ? 42 : undefined,path);
    }
  };
}

const select = profile => makeObserver(new Map(
  [...cases].filter(([,spec]) => spec.profile === profile)
),monitor);

export const lexicalDynamic = select("lexicalDynamic");
export const lexicalDynamicStrict = select("lexicalDynamicStrict");
export const lexicalDirectSloppy = select("lexicalDirectSloppy");
export const lexicalNamesSloppy = select("lexicalNamesSloppy");
