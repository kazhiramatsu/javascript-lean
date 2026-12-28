import assert from "node:assert/strict";
import { Script } from "node:vm";
import { sha256 } from "./inventory.mjs";
import { scriptContext } from "./realm.mjs";
import { bindings, makeObserver, noFailure } from "./try-flow.mjs";

const cases = new Map([
  ["test/language/statements/const/block-local-closure-get-before-initialization.js",{"sha256":"9c13d5947f59b485c43c4e304130aa38526426c83e0536ee6a77da789c12ec54","whereAt":"block","fixed":true,"operation":"get","probes":1}],
  ["test/language/statements/const/block-local-use-before-initialization-in-declaration-statement.js",{"sha256":"512f34b3f15414a32b7a69755e7b2793d70960b9ad23002ff7bcbbc2ed0db5fd","whereAt":"block","fixed":true,"operation":"direct","probes":1}],
  ["test/language/statements/const/block-local-use-before-initialization-in-prior-statement.js",{"sha256":"69e437d902731b6ce7fba6e3c007491a2ef693af244ddf6dceeaf493e1c0d4b6","whereAt":"block","fixed":true,"operation":"direct","probes":1}],
  ["test/language/statements/const/function-local-closure-get-before-initialization.js",{"sha256":"0583745f85f47e123c86f351e2ee6206768a136b01d7ea67a8bfd944d1be25d7","whereAt":"function","fixed":true,"operation":"get","probes":1}],
  ["test/language/statements/const/function-local-use-before-initialization-in-declaration-statement.js",{"sha256":"e7d8444d2f0b4be441fc475ea64830bc9c7b92c710625079398aea64eb8bbf39","whereAt":"function","fixed":true,"operation":"direct","probes":1}],
  ["test/language/statements/const/function-local-use-before-initialization-in-prior-statement.js",{"sha256":"6414f705080562badffd1c5065eaaaf69614c0df1cbef63ca0d3349e75b06806","whereAt":"function","fixed":true,"operation":"direct","probes":1}],
  ["test/language/statements/const/global-closure-get-before-initialization.js",{"sha256":"046146d739f9fee98d9ca76939afce99f1383b689a57c8d57199ab01c40556b2","whereAt":"global","fixed":true,"operation":"get","probes":1}],
  ["test/language/statements/let/block-local-closure-get-before-initialization.js",{"sha256":"5cf850a15f38a8cdcba2008cb0d52b55c0ad80a7379c145a3a2fc40c1c37b8c1","whereAt":"block","fixed":false,"operation":"get","probes":1}],
  ["test/language/statements/let/block-local-closure-set-before-initialization.js",{"sha256":"0e74795f26a3ba9321a19a2fc3e61ae59b73f22b0b1879223b7ddd5a20096865","whereAt":"block","fixed":false,"operation":"set","probes":1}],
  ["test/language/statements/let/block-local-use-before-initialization-in-declaration-statement.js",{"sha256":"59107e6adac568c0c24bcf2606b561c5137b73da67b9fb31e5ee3c78ae807347","whereAt":"block","fixed":false,"operation":"direct","probes":1}],
  ["test/language/statements/let/block-local-use-before-initialization-in-prior-statement.js",{"sha256":"376a0fccc5297912be1145eb9bcd784920c81ee23e2df6317385f44467cd6fee","whereAt":"block","fixed":false,"operation":"direct","probes":1}],
  ["test/language/statements/let/function-local-closure-get-before-initialization.js",{"sha256":"5529708ae6ed3a5a177f5f4ae30cf0e16782348ce656a502fb1ade2467c3bd5a","whereAt":"function","fixed":false,"operation":"get","probes":1}],
  ["test/language/statements/let/function-local-closure-set-before-initialization.js",{"sha256":"eb87df61a995bba285fae52e424b7b4e838fe6663773697cbfbab218280bc73a","whereAt":"function","fixed":false,"operation":"set","probes":1}],
  ["test/language/statements/let/function-local-use-before-initialization-in-declaration-statement.js",{"sha256":"4a20503d5508886f4818a78fdb3e8fea3819cb3e681e3a9650e0335b034532ed","whereAt":"function","fixed":false,"operation":"direct","probes":1}],
  ["test/language/statements/let/function-local-use-before-initialization-in-prior-statement.js",{"sha256":"e76fa05eeb4d43f8653961d1a38b7f401278d04aa255150815ad90748a655750","whereAt":"function","fixed":false,"operation":"direct","probes":1}],
  ["test/language/statements/let/global-closure-get-before-initialization.js",{"sha256":"d93d39987de2f6bfd29a875e9619594a964ce430fc86ccb8ca3441c57523c93b","whereAt":"global","fixed":false,"operation":"get","probes":1}],
  ["test/language/statements/let/global-closure-set-before-initialization.js",{"sha256":"21aacec9881f8259a018c5cebc7fef14cd9e5f3dbb8ec557485d3305e9607eef","whereAt":"global","fixed":false,"operation":"set","probes":1}],
]);

function inspect(ctx,code) {
  return new Script(code).runInContext(ctx,{timeout:1000});
}

function intrinsic(error,ref,path) {
  assert.equal(typeof error,"object",path);
  assert.ok(error !== null,path);
  assert.equal(Object.getPrototypeOf(error),ref.prototype,path);
  assert.equal(error.constructor,ref,path);
}

function globals(ctx,path,spec,mode) {
  const exposed = spec.operation !== "direct" &&
    (spec.whereAt === "global" || (spec.whereAt === "block" && mode === "sloppy"));
  const properties = new Map();
  if (exposed) {
    const f = ctx.f;
    assert.equal(typeof f,"function",path);
    assert.equal(f.name,"f",path);
    assert.equal(f.length,0,path);
    properties.set("f",f);
  }
  bindings(ctx,path,["x","f"],properties);
  if (spec.whereAt === "global") {
    assert.equal(inspect(ctx,"x"),spec.fixed ? 1 : undefined,path);
  } else {
    assert.throws(() => inspect(ctx,"x"),e => {
      intrinsic(e,ctx.ReferenceError,path);
      return true;
    },path);
  }
  return exposed;
}

// The extra callback invocation belongs only to this independent realm.
// Keep the original source unchanged. No access to a captured x is added
// to its function body.
function repeat(row,mode,spec,source) {
  const {path} = row;
  assert.equal(row.sha256,spec.sha256,path);
  assert.equal(sha256(source),spec.sha256,path);
  const ctx = scriptContext({codeGeneration:{strings:false,wasm:false}});
  const ref = ctx.ReferenceError;
  let captured,first;
  ctx.assert = {throws(expected,callback) {
    assert.equal(captured,undefined,path);
    assert.equal(expected,ref,path);
    captured = callback;
    assert.throws(() => Reflect.apply(callback,undefined,[]),error => {
      intrinsic(error,ref,path);
      first = error;
      return true;
    },path);
  }};
  const code = (mode === "strict" ? '"use strict";\n' : "") + source;
  const output = new Script(code,{filename:path}).runInContext(ctx,{timeout:1000});
  assert.equal(output,undefined,path);
  assert.equal(typeof captured,"function",path);
  const exposed = globals(ctx,path,spec,mode);
  ctx.repeatProbe = captured;
  if (spec.operation === "direct") {
    assert.throws(() => inspect(ctx,"repeatProbe()"),error => {
      intrinsic(error,ref,path);
      assert.notEqual(error,first,path);
      return true;
    },path);
    return;
  }
  assert.equal(inspect(ctx,"repeatProbe()"),undefined,path);
  if (exposed) {
    const result = inspect(ctx,"f()");
    if (spec.operation === "set") assert.equal(result,undefined,path);
    else if (spec.fixed) assert.equal(result,2,path);
    else assert.ok(Number.isNaN(result),path);
  }
  if (spec.whereAt === "global") {
    const assigned = spec.fixed || spec.operation === "set";
    assert.equal(inspect(ctx,"x"),assigned ? 1 : undefined,path);
  }
}

export const observer = makeObserver(cases,(ctx,row,mode,spec,source) => {
  const {path} = row;
  const clean = noFailure(ctx,path);
  const ref = ctx.ReferenceError;
  let assertions = 0, calls = 0, abrupt = 0;
  ctx.assert.throws = new Proxy(ctx.assert.throws,{
    apply(fn,receiver,args) {
      assert.equal(++assertions,1,path);
      assert.equal(args.length,2,path);
      assert.equal(args[0],ref,path);
      assert.equal(typeof args[1],"function",path);
      const callback = new Proxy(args[1],{
        apply(body,self,parameters) {
          assert.equal(++calls,1,path);
          assert.equal(parameters.length,0,path);
          try {
            return Reflect.apply(body,self,parameters);
          } catch (e) {
            intrinsic(e,ref,path);
            ++abrupt;
            throw e;
          }
        }
      });
      const result = Reflect.apply(fn,receiver,[ref,callback]);
      assert.equal(result,undefined,path);
      return result;
    }
  });
  return result => {
    assert.equal(result,undefined,path);
    clean();
    assert.equal(assertions,1,path);
    assert.equal(calls,1,path);
    assert.equal(abrupt,1,path);
    globals(ctx,path,spec,mode);
    repeat(row,mode,spec,source);
  };
});
