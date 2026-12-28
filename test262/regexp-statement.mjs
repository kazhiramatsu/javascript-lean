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

const evalDigests = new Map([
  ["test/language/statementList/eval-block-with-statment-regexp-literal-flags.js",
    "9da87e2f7a8e8b72867b80494712cbb929c1901e41d8b4d67a09641daed08f49"],
  ["test/language/statementList/eval-block-with-statment-regexp-literal.js",
    "e94f774e21dee120760e9e52b4298529648150e213ec2bf4ae2f050ba99e003f"],
]);

export const statementPath = path => evalDigests.has(path) ||
  /^test\/language\/statementList\/(?:block(?:-with-statment)?|class|fn)-regexp-literal(?:-flags)?\.js$/.test(path);

export function statementMetadata(row,profile) {
  assert.ok(statementPath(row.path),row.path);
  const digest = evalDigests.get(row.path);
  assert.equal(profile, digest ? "regExpStatementEval" : "regExpStatement",row.path);
  if (digest) assert.equal(row.sha256,digest,row.path);
  assert.deepEqual([row.flags,row.features,row.includes,row.modes,row.harness,row.phase,row.type],
    [["generated"],row.path.includes("/class-") ? ["class"] : [],[],["sloppy","strict"],["assert.js","sta.js"],"positive",null],
    row.path);
}

export function observeStatementEval(ctx,source,result,label,strict) {
  const match = /\/[A-Za-z0-9_]+\/[gimsy]*;'[)];\s*(?:\/\/[^\n]*\n\s*)?var (expected|sample) = (\d+);\s*$/.exec(source);
  assert.ok(match,label);
  const name = match[1] === "expected" ? "result" : "out";
  assert.equal(result,strict ? "use strict" : undefined,label);
  assert.equal(ctx[match[1]],Number(match[2]),label);
  observeRegExpStatement(ctx,match[0].split("'")[0],ctx[name],label);
}
