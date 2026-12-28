import assert from "node:assert/strict";
import { Script } from "node:vm";

// No Test262 assertion runs after the literal. Inspect the actual
// completion in its own realm, using the intrinsic test operation.
const prototype = new Script("RegExp.prototype");
export function observeRegExpStatement(ctx,source,result,label) {
  const literal = /\/([A-Za-z0-9_]+)\/([gimsy]*);\s*$/.exec(source);
  assert.ok(literal,label);
  const [,text,flags] = literal;
  const proto = prototype.runInContext(ctx,{ timeout:1000 });
  assert.equal(Object.getPrototypeOf(result),proto,label);
  assert.equal(result.lastIndex,0,label);
  assert.equal(result.flags,[...flags].sort().join(""),label);
  assert.equal(Reflect.apply(proto.test,result,[""]),false,label);
  assert.equal(Reflect.apply(proto.test,result,[text]),true,label);
  assert.equal(result.lastIndex,/[gy]/.test(flags) ? text.length : 0,label);
}
