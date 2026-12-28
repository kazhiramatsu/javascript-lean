import assert from "node:assert/strict";
import { Script } from "node:vm";

const cases = new Map([
  ["test/language/statements/for-in/head-decl-expr.js",{"sha256":"752f7a4a8e02fa38a20eec4ae247f3d6e78bc647f196836a7f494c0842b6e47b","profile":"forInHead","kind":"head-decl-expr","probes":2}],
  ["test/language/statements/for-in/head-expr-expr.js",{"sha256":"c0cbab952370f1727c9a0d374579df66da373ee766a6944d168aa51dfcb02848","profile":"forInHead","kind":"head-expr-expr","probes":2}],
  ["test/language/statements/for-in/head-let-destructuring.js",{"sha256":"89de968bda7d6c8c90fc452e63dc2a952f8aa5365980640fc3c09da5b0053ff7","profile":"forInHead","kind":"head-let-destructuring","probes":2}],
  ["test/language/statements/for-in/head-lhs-cover.js",{"sha256":"26dcb7d6f4dd0533fc5f751af10a3264850b3555287fe82f969b75e9e12fc4c0","profile":"forInHead","kind":"head-lhs-cover","probes":2}],
  ["test/language/statements/for-in/head-lhs-let.js",{"sha256":"0df644d64136da8c462737436997306b8a843310fd225eb1da1867e49ccc8019","profile":"forInHeadSloppy","kind":"head-lhs-let","probes":2}],
  ["test/language/statements/for-in/head-lhs-member.js",{"sha256":"5a7cbb43050f2042a781a6fae67099b0450f7cfe6d46a92385e9010046d5b3e9","profile":"forInHead","kind":"head-lhs-member","probes":2}],
  ["test/language/statements/for-in/head-var-bound-names-dup.js",{"sha256":"f68ec44fa4c034eeb99b5dbb460022faba78756b748e5a53331b1dc9120a643c","profile":"forInHead","kind":"head-var-bound-names-dup","probes":2}],
  ["test/language/statements/for-in/head-var-bound-names-in-stmt.js",{"sha256":"73f6d8bea7ebd73686600666dea01092aae6379238f85dcacd1bed4023fe96e6","profile":"forInHead","kind":"head-var-bound-names-in-stmt","probes":2}],
  ["test/language/statements/for-in/head-var-bound-names-let.js",{"sha256":"68ab7d2cdeecdf4ffd0f03501df0e4226e7c833f90fa98f26d10a3b870dacdfd","profile":"forInHeadSloppy","kind":"head-var-bound-names-let","probes":2}],
  ["test/language/statements/for-in/head-var-expr.js",{"sha256":"77b38c71d554de6410bdf0a9cc5d9e02f5c46cff943a8fc64baee378906fb80c","profile":"forInHead","kind":"head-var-expr","probes":2}],
  ["test/language/statements/for-in/identifier-let-allowed-as-lefthandside-expression-not-strict.js",{"sha256":"8d4eccda74124cb055186ea893ae295be04fc7c8c52ae00143845c1ae4b59da5","profile":"forInHeadSloppy","kind":"identifier-let-allowed-as-lefthandside-expression-not-strict","probes":0}],
  ["test/language/statements/for-in/let-block-with-newline.js",{"sha256":"a9204e52364e56c7ea38c24406dcefcdb94ec2abc667862812a829b75a87c8d9","profile":"forInHeadSloppy","kind":"let-block-with-newline","probes":0}],
  ["test/language/statements/for-in/let-identifier-with-newline.js",{"sha256":"a852b0e3ec0c91488ed5a004885cebd51c66fd59f8631a7478bdcac23931ebc8","profile":"forInHeadSloppy","kind":"let-identifier-with-newline","probes":0}],
]);

function observer(profile) {
  return {
    paths: [...cases].filter(([,spec]) => spec.profile === profile).map(([path]) => path),
    get: path => cases.get(path),
    monitor: monitorForInHead,
  };
}

export const forInHead = observer("forInHead");
export const forInHeadSloppy = observer("forInHeadSloppy");

function inspect(ctx,src) {
  return new Script(src,{ filename:"loop-inspection.js" }).runInContext(ctx,{ timeout:1000 });
}

function expected(kind) {
  const eq = (v,...message) => [v,v,...message];
  switch (kind) {
    case "head-lhs-let": return [eq("key","IdentifierReference"),eq("key","MemberExpression")];
    case "head-let-destructuring": return [eq("undefined","binding is block-scoped"),eq("k")];
    case "head-var-bound-names-dup": return [eq("b"),eq(1)];
    case "head-decl-expr":
    case "head-expr-expr":
    case "head-var-expr": return [eq("key"),eq(1)];
    case "head-lhs-cover":
    case "head-lhs-member":
    case "head-var-bound-names-let":
    case "head-var-bound-names-in-stmt": return [eq("attr"),eq(1)];
    case "identifier-let-allowed-as-lefthandside-expression-not-strict":
    case "let-block-with-newline":
    case "let-identifier-with-newline": return [];
    default: assert.fail(kind);
  }
}

function monitorForInHead(ctx,row,mode,spec) {
  const { path } = row;
  assert.equal(cases.get(path),spec,path);
  assert.ok(mode === "sloppy" || (spec.profile === "forInHead" && mode === "strict"),path);
  const { kind,probes } = spec;
  const comparisons = expected(kind);
  assert.equal(comparisons.length,probes,path);
  const proto = inspect(ctx,"Array.prototype");
  assert.equal(proto.length,0,path);
  assert.ok(!Object.hasOwn(proto,"1"),path);
  let count = 0;
  ctx.assert.sameValue = new Proxy(ctx.assert.sameValue,{
    apply(fn,receiver,args) {
      const result = Reflect.apply(fn,receiver,args);
      assert.equal(result,undefined,path);
      assert.ok(count < probes,path);
      const values = comparisons[count];
      assert.equal(args.length,values.length,path);
      values.forEach((value,i) => assert.equal(args[i],value,path));
      if (kind === "head-lhs-let") {
        assert.equal(ctx.let,"key",path);
        assert.equal(ctx.value,count === 0 ? undefined : "key",path);
        assert.equal(proto.length,count === 0 ? 0 : 2,path);
      }
      count++;
      return result;
    }
  });
  return result => {
    assert.equal(count,probes,path);
    const assigned = kind === "let-identifier-with-newline";
    assert.equal(result,assigned ? 1 : undefined,path);
    if (kind === "head-lhs-let" || kind === "head-let-destructuring") {
      assert.equal(Object.getPrototypeOf(ctx.obj),null,path);
      assert.equal(ctx.obj.key,1,path);
      assert.equal(ctx.value,kind === "head-lhs-let" ? "key" : "k",path);
      if (kind === "head-lhs-let") {
        // Only host-realm inspection after the prototype has been modified.
        const d = Object.getOwnPropertyDescriptor(proto,"1");
        assert.equal(d.get,undefined,path);
        assert.equal(typeof d.set,"function",path);
        assert.equal(d.enumerable,false,path);
        assert.equal(d.configurable,false,path);
        assert.equal(proto.length,2,path);
        assert.equal(ctx.let,"key",path);
        return;
      }
      assert.equal(inspect(ctx,"typeof x"),"undefined",path);
    } else if (kind.startsWith("let-")) {
      assert.ok(inspect(ctx,"Object.prototype.hasOwnProperty.call(globalThis,'x')"),path);
      assert.equal(ctx.x,assigned ? 1 : undefined,path);
    } else if (probes === 0) {
      assert.ok(!Object.hasOwn(ctx,"let"),path);
    } else {
      assert.equal(ctx.iterCount,1,path);
      if (kind === "head-decl-expr") assert.equal(inspect(ctx,"typeof x"),"undefined",path);
      else if (kind === "head-var-bound-names-let") assert.equal(ctx.let,"attr",path);
      else if (kind === "head-lhs-member") {
        const d = Object.getOwnPropertyDescriptor(ctx.x,"y");
        assert.equal(d.value,"attr",path);
        assert.ok(d.writable && d.enumerable && d.configurable,path);
      } else assert.equal(ctx.x,comparisons[0][0],path);
    }
    assert.equal(proto.length,0,path);
  };
}
