import assert from "node:assert/strict";
import { Script } from "node:vm";

const cases = new Map([
  ["test/language/statements/for-of/head-const-bound-names-fordecl-tdz.js",{"sha256":"dd2ab731f930093395276edfd18d72f5b6ba1b9e5d21c87efc8e00e52a83504f","profile":"forOfScope","kind":"head-const-bound-names-fordecl-tdz","probes":1}],
  ["test/language/statements/for-of/head-const-fresh-binding-per-iteration.js",{"sha256":"493b9d476fe4a81db5343027c43f30746c6438ab62d0b305662a08e8a674de24","profile":"forOfScope","kind":"head-const-fresh-binding-per-iteration","probes":4}],
  ["test/language/statements/for-of/head-let-bound-names-fordecl-tdz.js",{"sha256":"e707464896212da3750b3fd106a1d2921a1091a2afca4c77adeee31e5dc575b9","profile":"forOfScope","kind":"head-let-bound-names-fordecl-tdz","probes":1}],
  ["test/language/statements/for-of/head-let-destructuring.js",{"sha256":"1c6829fc256c10d9c2d53439f4843fed05a2278a55d07581939b52c6eca6b011","profile":"forOfScope","kind":"head-let-destructuring","probes":2}],
  ["test/language/statements/for-of/head-let-fresh-binding-per-iteration.js",{"sha256":"4ef1bfc2817ba940ef5dd2aced695f11f105c457be041d398d785f34b9f5903d","profile":"forOfScope","kind":"head-let-fresh-binding-per-iteration","probes":4}],
  ["test/language/statements/for-of/head-var-bound-names-dup.js",{"sha256":"f4b0e624fd1a0be94adc64a7fe752cdc7e3a55df6d40aec77931e97e1a2d9fc2","profile":"forOfScope","kind":"head-var-bound-names-dup","probes":2}],
  ["test/language/statements/for-of/head-var-bound-names-in-stmt.js",{"sha256":"12af6b9dcf4ea3bfd803f7d0e58eff04d66ea49d33c29f3831d8c078cd712d76","profile":"forOfScope","kind":"head-var-bound-names-in-stmt","probes":2}],
  ["test/language/statements/for-of/scope-body-lex-boundary.js",{"sha256":"1b4732104143091bd121d0282978af0f099ba1369d05d6cb0cd1beb2bc49d82f","profile":"forOfScope","kind":"scope-body-lex-boundary","probes":2}],
  ["test/language/statements/for-of/scope-body-lex-close.js",{"sha256":"37fdb45c874e1ba0a325f049f689da7235cf0535c72b6ef289cadf74b28e7b36","profile":"forOfScope","kind":"scope-body-lex-close","probes":3}],
  ["test/language/statements/for-of/scope-body-lex-open.js",{"sha256":"68d5b00afae72ad87bae191d56169d28c7c2e1b2817d11a38df73210a3e6c54b","profile":"forOfScope","kind":"scope-body-lex-open","probes":4}],
  ["test/language/statements/for-of/scope-body-var-none.js",{"sha256":"6e58ab78771216d6c433a7c33529c0012001361279fc639a00a1b8d0bcf31088","profile":"forOfScope","kind":"scope-body-var-none","probes":5}],
  ["test/language/statements/for-of/scope-head-lex-close.js",{"sha256":"5e603c7c2e6aa9e680a620a7f20075e5b43815c256f5a2fcc2b0411b73cb9616","profile":"forOfScope","kind":"scope-head-lex-close","probes":3}],
  ["test/language/statements/for-of/scope-head-lex-open.js",{"sha256":"193d0b373471cf007510e98538e1c5b66cd8ca6108ddf6802bf9bd8f23df69d3","profile":"forOfScope","kind":"scope-head-lex-open","probes":2}],
  ["test/language/statements/for-of/head-var-bound-names-let.js",{"sha256":"4ae04c5b3029b52726c9b4a79348d362228125ac8d61d9cd6239f435e39dda06","profile":"forOfScopeSloppy","kind":"head-var-bound-names-let","probes":2}],
  ["test/language/statements/for-of/let-block-with-newline.js",{"sha256":"7ed01dc91284f3ef41f558b43bdc64e344da0c1795dc782940b5935d31c54f8a","profile":"forOfScopeSloppy","kind":"let-block-with-newline","probes":0}],
  ["test/language/statements/for-of/let-identifier-with-newline.js",{"sha256":"bdfc6bafdca2827acaf122ebcf5f02b39655b3926b77f2836f1d725003b2105f","profile":"forOfScopeSloppy","kind":"let-identifier-with-newline","probes":0}],
  ["test/language/statements/for-of/scope-head-var-none.js",{"sha256":"ad40cbb12ec8ef496589b172141ae16e13e756d7444e9b12e2daf725c0954bcf","profile":"forOfScopeEval","kind":"scope-head-var-none","probes":5}],
]);

function observer(profile) {
  return {
    paths: [...cases].filter(([,spec]) => spec.profile === profile).map(([path]) => path),
    get: path => cases.get(path),
    monitor: monitorForOfScope,
  };
}

export const forOfScope = observer("forOfScope");
export const forOfScopeSloppy = observer("forOfScopeSloppy");
export const forOfScopeEval = observer("forOfScopeEval");

function inspect(ctx,src) {
  return new Script(src,{ filename:"for-of-inspection.js" }).runInContext(ctx,{ timeout:1000 });
}

function expected(kind) {
  const tdz = ["ReferenceError"];
  const equal = (x,...msg) => ["sameValue",x,x,...msg];
  const decl = equal("inside","reference from ForDeclaration");
  const body = equal("inside","reference from statement body");
  const before = equal(2,"reference preceding statement");
  const expr = equal(2,"reference from AssignmentExpression");
  const tails = [equal(2,"reference from statement body"),equal(2,"reference following statement")];
  switch (kind) {
    case "head-const-bound-names-fordecl-tdz":
    case "head-let-bound-names-fordecl-tdz": return [tdz];
    case "head-const-fresh-binding-per-iteration":
    case "head-let-fresh-binding-per-iteration":
      return [equal(6,"The value of `s` is `6`"),
              ...[1,2,3].map((v,i) => equal(v,"`f["+i+"]()` returns `"+v+"`"))];
    case "head-let-destructuring": return [equal("undefined","binding is block-scoped"),equal(34)];
    case "head-var-bound-names-dup": return [equal(2),equal(1)];
    case "head-var-bound-names-in-stmt": return [equal(99),equal(1)];
    case "head-var-bound-names-let": return [equal(23),equal(1)];
    case "scope-body-lex-boundary": return [equal("first"),equal("second")];
    case "scope-body-lex-close": return [decl,body,equal("outside")];
    case "scope-body-lex-open": return [equal("outside"),tdz,decl,body];
    case "scope-head-lex-close": return [tdz,decl,body];
    case "scope-head-lex-open": return [equal("outside"),tdz];
    case "scope-body-var-none": return [before,expr,equal(2,"reference from ForDelaration"),...tails];
    case "scope-head-var-none": return [before,equal(2,"reference from ForDeclaration"),expr,...tails];
    case "let-block-with-newline":
    case "let-identifier-with-newline": return [];
    default: return assert.fail(kind);
  }
}

function monitorForOfScope(ctx,row,mode,spec) {
  const { path } = row;
  assert.equal(cases.get(path),spec,path);
  assert.ok(mode === "sloppy" || (spec.profile === "forOfScope" && mode === "strict"),path);
  const { kind,probes } = spec;
  const error = inspect(ctx,"ReferenceError");
  const comparisons = expected(kind);
  assert.equal(comparisons.length,probes,path);
  let count = 0;
  for (const name of ["throws","sameValue"]) {
    ctx.assert[name] = new Proxy(ctx.assert[name],{
      apply(fn,receiver,args) {
        const result = Reflect.apply(fn,receiver,args);
        assert.equal(result,undefined,path);
        assert.ok(count < probes,path);
        if (name === "throws") {
          assert.equal(args.length,2,path);
          assert.equal(args[0],error,path);
          assert.equal(typeof args[1],"function",path);
          if (kind.startsWith("scope-")) assert.equal(args[1],ctx.probeExpr,path);
          assert.deepEqual(comparisons[count],["ReferenceError"],path);
        } else {
          assert.deepEqual([name,...args],comparisons[count],path);
        }
        count++;
        return result;
      }
    });
  }
  return result => {
    assert.equal(count,probes,path);
    const assigned = kind === "let-identifier-with-newline";
    assert.equal(result,assigned ? 1 : undefined,path);
    if (kind.startsWith("let-")) {
      assert.ok(inspect(ctx,"Object.prototype.hasOwnProperty.call(globalThis,\"x\")"),path);
      assert.equal(ctx.x,assigned ? 1 : undefined,path);
    } else if (kind.startsWith("head-var-")) {
      assert.equal(ctx.iterCount,1,path);
      if (kind.endsWith("-let")) assert.equal(ctx.let,23,path);
      else assert.equal(ctx.x,kind.endsWith("-dup") ? 2 : 99,path);
    } else if (kind === "head-let-destructuring") {
      assert.equal(ctx.value,34,path);
      assert.equal(inspect(ctx,"typeof x"),"undefined",path);
    } else if (kind.endsWith("-fresh-binding-per-iteration")) {
      const functions = Array.from(inspect(ctx,"f"));
      assert.equal(inspect(ctx,"s"),6,path);
      assert.equal(new Set(functions).size,3,path);
      assert.deepEqual(functions.map(f => f()),[1,2,3],path);
      assert.equal(inspect(ctx,"typeof x"),"undefined",path);
    } else if (kind.endsWith("-var-none")) {
      assert.equal(ctx.x,2,path);
      const fs = [ctx.probeBefore,ctx.probeDecl,ctx.probeExpr,ctx.probeBody];
      assert.equal(new Set(fs).size,4,path);
      assert.deepEqual(fs.map(f => f()),[2,2,2,2],path);
      if (kind === "scope-body-var-none") assert.equal(ctx.___,ctx.probeBody,path);
    } else if (kind.startsWith("scope-")) {
      assert.equal(inspect(ctx,"x"),"outside",path);
      assert.ok(!Object.hasOwn(ctx,"x"),path);
      if (kind.endsWith("-boundary")) {
        assert.notEqual(ctx.probeFirst,ctx.probeSecond,path);
        assert.deepEqual([ctx.probeFirst(),ctx.probeSecond()],["first","second"],path);
      } else {
        if (kind.endsWith("-open")) assert.equal(ctx.probeBefore(),"outside",path);
        if (kind !== "scope-body-lex-close") {
          assert.throws(() => ctx.probeExpr(),e => e.constructor === error,path);
        }
        if (kind !== "scope-head-lex-open") {
          assert.notEqual(ctx.probeDecl,ctx.probeBody,path);
          assert.deepEqual([ctx.probeDecl(),ctx.probeBody()],["inside","inside"],path);
        }
      }
    } else assert.equal(inspect(ctx,"typeof x"),"undefined",path);
  };
}
