import assert from "node:assert/strict";
import { Script } from "node:vm";

const cases = new Map([
  ["test/language/statements/for-in/head-const-bound-names-fordecl-tdz.js",{"sha256":"f0b0b8dfbfcfb763a9955f2081f6c3fcfb23bc634880b8f6eedb8516406da830","profile":"forInScope","kind":"head-const-bound-names-fordecl-tdz","probes":1}],
  ["test/language/statements/for-in/head-const-fresh-binding-per-iteration.js",{"sha256":"72988fd598245f01ae754cb7a47f40a9cf7051ce23e1266cc76659a7fcac0b56","profile":"forInScope","kind":"head-const-fresh-binding-per-iteration","probes":1}],
  ["test/language/statements/for-in/head-let-bound-names-fordecl-tdz.js",{"sha256":"fdb2b130eb2bf99557c1215470b54114bda8b7b48f0049fcf9f21fd29f8e7183","profile":"forInScope","kind":"head-let-bound-names-fordecl-tdz","probes":1}],
  ["test/language/statements/for-in/head-let-fresh-binding-per-iteration.js",{"sha256":"610777cd05f796ee6995fce1ddb682c44e572929d1bfbdb623daa1be649d0064","profile":"forInScope","kind":"head-let-fresh-binding-per-iteration","probes":6}],
  ["test/language/statements/for-in/scope-body-lex-boundary.js",{"sha256":"2a5f14f2e5374ba0c971e8bfba277666dc679a3fb8084f037e3d2a516e120ff3","profile":"forInScope","kind":"scope-body-lex-boundary","probes":3}],
  ["test/language/statements/for-in/scope-body-lex-close.js",{"sha256":"0c7cbf9a0115be17439a383060f2f951a9740975c4425ae10da7870f8219b143","profile":"forInScope","kind":"scope-body-lex-close","probes":3}],
  ["test/language/statements/for-in/scope-body-lex-open.js",{"sha256":"4748937c2fed850d7a6e3bce61244f7ce0a15f8a46227a72fd2fef9baae033d3","profile":"forInScope","kind":"scope-body-lex-open","probes":4}],
  ["test/language/statements/for-in/scope-body-var-none.js",{"sha256":"5ee52a55f5fa0fb0df2828d0d0d3ced1a422633ff0955bdc5e0b0ebe77cb0c66","profile":"forInScope","kind":"scope-body-var-none","probes":5}],
  ["test/language/statements/for-in/scope-head-lex-close.js",{"sha256":"97dfecc03fd623b3384bae9caa48d84fef35984aa291f686c25dd1c434210070","profile":"forInScope","kind":"scope-head-lex-close","probes":3}],
  ["test/language/statements/for-in/scope-head-lex-open.js",{"sha256":"569b63e8516292931e6feede14441dab5e490a658883c70c2635d3e1f3a3d3b9","profile":"forInScope","kind":"scope-head-lex-open","probes":2}],
  ["test/language/statements/for-in/scope-head-var-none.js",{"sha256":"c961bd8c9b7b84752c2d07e3baf3ffaa4cf84e2dd21cf6b18a7a7a4aa9b59e43","profile":"forInScopeEval","kind":"scope-head-var-none","probes":5}],
]);

function observer(profile) {
  return {
    paths: [...cases].filter(([,spec]) => spec.profile === profile).map(([path]) => path),
    get: path => cases.get(path),
    monitor: monitorForInScope,
  };
}

export const forInScope = observer("forInScope");
export const forInScopeEval = observer("forInScopeEval");

function inspect(ctx,src) {
  return new Script(src,{ filename:"for-of-inspection.js" }).runInContext(ctx,{ timeout:1000 });
}

function expected(kind) {
  const equal = (x,...msg) => ["sameValue",x,x,...msg];
  const tdz = ["throws"];
  const lexical = [equal("i","reference from ForDeclaration"),equal("i","reference from statement body")];
  const before = equal(2,"reference preceding statement");
  const decl = equal(2,"reference from ForDeclaration");
  const expr = equal(2,"reference from AssignmentExpression");
  const tails = [equal(2,"reference from statement body"),equal(2,"reference following statement")];
  switch (kind) {
    case "head-const-bound-names-fordecl-tdz":
    case "head-let-bound-names-fordecl-tdz": return [tdz];
    case "head-const-fresh-binding-per-iteration":
      return [equal("123","The value of `s` is `'123'`")];
    case "head-let-fresh-binding-per-iteration":
      return ["a","b","c"].flatMap(name => [equal("function",'property definition: "' + name + '"'),equal(name)]);
    case "scope-body-lex-boundary":
      return [["notSameValue","a","b"],["assert",true,'First binding is either "a" or "b"'],
        ["assert",true,'Second binding is either "a" or "b"']];
    case "scope-body-lex-close": return [...lexical,equal("outside")];
    case "scope-body-lex-open": return [equal("outside"),tdz,...lexical];
    case "scope-head-lex-close": return [tdz,...lexical];
    case "scope-head-lex-open": return [equal("outside"),tdz];
    case "scope-body-var-none": return [before,expr,decl,...tails];
    case "scope-head-var-none": return [before,decl,expr,...tails];
    default: assert.fail(kind);
  }
}

function monitorForInScope(ctx,row,mode,spec) {
  const { path } = row;
  assert.equal(cases.get(path),spec,path);
  assert.ok(mode === "sloppy" || (spec.profile === "forInScope" && mode === "strict"),path);
  const { kind,probes } = spec;
  const ErrorCtor = inspect(ctx,"ReferenceError");
  const comparisons = expected(kind);
  assert.equal(comparisons.length,probes,path);
  let count = 0;
  function observe(name,original) {
    return new Proxy(original,{
      apply(fn,receiver,args) {
        const result = Reflect.apply(fn,receiver,args);
        assert.equal(result,undefined,path);
        assert.ok(count < probes,path);
        const [method,...values] = comparisons[count];
        assert.equal(name,method,path);
        if (name === "throws") {
          assert.equal(args.length,2,path);
          assert.equal(args[0],ErrorCtor,path);
          assert.equal(typeof args[1],"function",path);
          if (kind.startsWith("scope-")) assert.equal(args[1],ctx.probeExpr,path);
        } else {
          assert.equal(args.length,values.length,path);
          values.forEach((v,i) => assert.equal(args[i],v,path));
        }
        count++;
        return result;
      }
    });
  }
  for (const name of ["sameValue","throws","notSameValue"]) {
    ctx.assert[name] = observe(name,ctx.assert[name]);
  }
  if (kind === "scope-body-lex-boundary") ctx.assert = observe("assert",ctx.assert);
  return result => {
    assert.equal(result,undefined,path);
    assert.equal(count,probes,path);
    if (kind.startsWith("head-")) {
      assert.equal(inspect(ctx,"typeof x"),"undefined",path);
      if (kind === "head-const-fresh-binding-per-iteration") {
        assert.equal(inspect(ctx,"s"),"123",path);
      } else if (kind === "head-let-fresh-binding-per-iteration") {
        assert.equal(Object.getPrototypeOf(ctx.obj),null,path);
        assert.deepEqual(Object.keys(ctx.fns),["a","b","c"],path);
        const fs = Object.values(ctx.fns);
        assert.equal(new Set(fs).size,3,path);
        assert.deepEqual(fs.map(f => f()),["a","b","c"],path);
      }
    } else if (kind.endsWith("-var-none")) {
      assert.equal(ctx.x,2,path);
      const fs = [ctx.probeBefore,ctx.probeDecl,ctx.probeExpr,ctx.probeBody];
      assert.equal(new Set(fs).size,4,path);
      assert.deepEqual(fs.map(f => f()),[2,2,2,2],path);
      if (kind === "scope-body-var-none") assert.equal(ctx.__,ctx.probeBody,path);
    } else {
      assert.equal(inspect(ctx,"x"),"outside",path);
      assert.ok(!Object.hasOwn(ctx,"x"),path);
      if (kind.endsWith("-boundary")) {
        assert.notEqual(ctx.probeFirst,ctx.probeSecond,path);
        assert.equal(ctx.probeFirst(),"a",path);
        assert.equal(ctx.probeSecond(),"b",path);
      } else {
        if (kind.endsWith("-open")) assert.equal(ctx.probeBefore(),"outside",path);
        if (kind !== "scope-body-lex-close") {
          assert.throws(() => ctx.probeExpr(),e => e.constructor === ErrorCtor,path);
        }
        if (kind !== "scope-head-lex-open") {
          assert.notEqual(ctx.probeDecl,ctx.probeBody,path);
          assert.equal(ctx.probeDecl(),"i",path);
          assert.equal(ctx.probeBody(),"i",path);
        }
      }
    }
  };
}
