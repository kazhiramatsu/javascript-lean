// Pinned proposal-decorators scripts. Compile only, in the Script goal.
// Do not transform source, run a harness, evaluate a decorator, or accept
// unrelated parser and runtime errors as evidence of missing syntax.
import assert from "node:assert/strict";
import { Script } from "node:vm";
import { sha256 } from "./inventory.mjs";

const helpers = new Map([
  ["assert.js","206e274ca325eb8a652e3911c3fbd090e2480d11ed7579dc17a5d17a2360ed48"],
  ["sta.js","1930c54af79455c484799f43e9a28e2b2f15c40d0917c9941ca54e26db243f35"]
]);

const cases = new Map([
  ["test/language/expressions/class/decorator/syntax/class-valid/decorator-member-expr-private-identifier.js",{"sha256":"171e072939203aaf69951149bc11d3c61716490462c37b4eedc6c3b01f1b11cd","kind":"unrecognizedAt","probes":2,"profile":"decoratorPrivate","line":46,"col":13,"token":"@"}],
  ["test/language/expressions/class/decorator/syntax/valid/decorator-call-expr-identifier-reference-yield.js",{"sha256":"2b6d11d988633a4c186510313ca7a66ea88d6a365ead3743926766e2025c5ffd","kind":"unrecognizedAt","probes":1,"profile":"decoratorYield","line":44,"col":9,"token":"@"}],
  ["test/language/expressions/class/decorator/syntax/valid/decorator-call-expr-identifier-reference.js",{"sha256":"b56e208eea5e1b7fd57bb68027d26c2cc72fdf693a3571d4850eccf7702c7749","kind":"unrecognizedAt","probes":2,"profile":"decoratorGroup","line":51,"col":9,"token":"@"}],
  ["test/language/expressions/class/decorator/syntax/valid/decorator-member-expr-decorator-member-expr.js",{"sha256":"63de8eeb0d5d5e4b48af7467d702f2071737b70171f7b2f08a01d6691537b74e","kind":"unrecognizedAt","probes":2,"profile":"decoratorGroup","line":43,"col":9,"token":"@"}],
  ["test/language/expressions/class/decorator/syntax/valid/decorator-member-expr-identifier-reference-yield.js",{"sha256":"ed3d1d6d52bd9adf50a16a67f1e6522c15bff5f48f285180e42196506c19614f","kind":"unrecognizedAt","probes":1,"profile":"decoratorYield","line":33,"col":9,"token":"@"}],
  ["test/language/expressions/class/decorator/syntax/valid/decorator-member-expr-identifier-reference.js",{"sha256":"67e6ca53d872208745725ed5fb865c65b1fab827af58b9da92d1c1f231160299","kind":"unrecognizedAt","probes":2,"profile":"decoratorGroup","line":40,"col":9,"token":"@"}],
  ["test/language/expressions/class/decorator/syntax/valid/decorator-parenthesized-expr-identifier-reference-yield.js",{"sha256":"6faf9241d5f932b4bd3e3d1c8d8a60e3e7b97f4a142eff8c4e5ba00b8a5bbe8c","kind":"unrecognizedAt","probes":1,"profile":"decoratorYield","line":51,"col":9,"token":"@"}],
  ["test/language/expressions/class/decorator/syntax/valid/decorator-parenthesized-expr-identifier-reference.js",{"sha256":"a349c23c5019355a7dfbc04df6ac9cbada6287917bd41db52be8b283c697f8b8","kind":"unrecognizedAt","probes":2,"profile":"decoratorGroup","line":53,"col":9,"token":"@"}],
  ["test/language/expressions/class/elements/syntax/valid/grammar-field-accessor.js",{"sha256":"fe6d8eb0cfed156e4ca3184dca9632d6f028bd2abe5cefac3e7cc954b5ce5b50","kind":"misparsedAccessor","probes":2,"profile":"decoratorAccessor","line":18,"col":12,"token":"$"}],
  ["test/language/statements/class/decorator/syntax/class-valid/decorator-member-expr-private-identifier.js",{"sha256":"affdc68267c8de8c784c1d7be27014ad2b93582b74f56e393ce2febe40355b66","kind":"unrecognizedAt","probes":2,"profile":"decoratorPrivate","line":47,"col":5,"token":"@"}],
  ["test/language/statements/class/decorator/syntax/valid/class-element-decorator-call-expr-identifier-reference.js",{"sha256":"c7aa48d570ecc7621e454963343e7254fd3727bd3ea6cad1be29a52648526fcf","kind":"unrecognizedAt","probes":2,"profile":"decoratorElement","line":57,"col":3,"token":"@"}],
  ["test/language/statements/class/decorator/syntax/valid/class-element-decorator-member-expr-decorator-member-expr.js",{"sha256":"c6152288c422b2c5b7cfa2adcdd66acf34b6c9c61361fe8db9819bfcbd46f646","kind":"unrecognizedAt","probes":2,"profile":"decoratorElement","line":49,"col":3,"token":"@"}],
  ["test/language/statements/class/decorator/syntax/valid/class-element-decorator-member-expr-identifier-reference.js",{"sha256":"fa376b29906a7e873e43ab875726a70d269b1f2a4a0111a714c898d3650f9049","kind":"unrecognizedAt","probes":2,"profile":"decoratorElement","line":46,"col":3,"token":"@"}],
  ["test/language/statements/class/decorator/syntax/valid/class-element-decorator-parenthesized-expr-identifier-reference.js",{"sha256":"cc126e1b62cdcfaffd5214121fd07e385c3e03be9893c78e212d79cc692796c9","kind":"unrecognizedAt","probes":2,"profile":"decoratorElement","line":59,"col":3,"token":"@"}],
  ["test/language/statements/class/decorator/syntax/valid/decorator-call-expr-identifier-reference-yield.js",{"sha256":"4f90e853d182bf3ac134a82be4ab73d742c49d7ca2ba7d3426be1ef6e8db6ec9","kind":"unrecognizedAt","probes":1,"profile":"decoratorYield","line":45,"col":1,"token":"@"}],
  ["test/language/statements/class/decorator/syntax/valid/decorator-call-expr-identifier-reference.js",{"sha256":"a48d1d7ba3528e697cfdb02ab708dc02bc52ea80e65535930bfc694b30cb7401","kind":"unrecognizedAt","probes":2,"profile":"decoratorGroup","line":52,"col":1,"token":"@"}],
  ["test/language/statements/class/decorator/syntax/valid/decorator-member-expr-decorator-member-expr.js",{"sha256":"9aab23f336467beb6ed1c2248d6db61b1c6ca8ad20efd38a50478f0bebe00731","kind":"unrecognizedAt","probes":2,"profile":"decoratorGroup","line":44,"col":1,"token":"@"}],
  ["test/language/statements/class/decorator/syntax/valid/decorator-member-expr-identifier-reference-yield.js",{"sha256":"a22aec810baac0558de53e9906b8658e5332f138ffa293f34649f33ab2ae8db5","kind":"unrecognizedAt","probes":1,"profile":"decoratorYield","line":34,"col":1,"token":"@"}],
  ["test/language/statements/class/decorator/syntax/valid/decorator-member-expr-identifier-reference.js",{"sha256":"17d6a79a170c85b7d752b71169d5b2e9907f8c945ab76dccc66c06b589315482","kind":"unrecognizedAt","probes":2,"profile":"decoratorGroup","line":41,"col":1,"token":"@"}],
  ["test/language/statements/class/decorator/syntax/valid/decorator-parenthesized-expr-identifier-reference-yield.js",{"sha256":"6ed3b486ea1d857758745097732316fa4d387f4df6fe23a4bcfa438e22a8b84f","kind":"unrecognizedAt","probes":1,"profile":"decoratorYield","line":52,"col":1,"token":"@"}],
  ["test/language/statements/class/decorator/syntax/valid/decorator-parenthesized-expr-identifier-reference.js",{"sha256":"9d642b8950edc4016cb8419a2dfb4c9a747b917082b6b20408ce557d5bf55209","kind":"unrecognizedAt","probes":2,"profile":"decoratorGroup","line":54,"col":1,"token":"@"}],
  ["test/language/statements/class/elements/syntax/valid/grammar-field-accessor.js",{"sha256":"8cd2c009e80da67fb703278693d604295e33b1b9bb658046922c0991399d8142","kind":"misparsedAccessor","probes":2,"profile":"decoratorAccessor","line":18,"col":12,"token":"$"}],
]);

export function decoratorProfile(path) {
  return cases.get(path)?.profile;
}

export function decoratorPaths(profile) {
  return [...cases].filter(([,plan]) => plan.profile === profile).map(([path]) => path).sort();
}

export function validateDecorator(row,profile) {
  const {path} = row;
  const plan = cases.get(path);
  assert.ok(plan,path);
  assert.equal(plan.profile,profile,path);
  assert.equal(row.sha256,plan.sha256,path);
  assert.equal(row.phase,"positive",path);
  assert.equal(row.type,null,path);
  assert.deepEqual(row.includes,[],path);
  assert.deepEqual(row.harness,[...helpers.keys()],path);
  const diagnostic = profile === "decoratorYield";
  assert.deepEqual(row.flags,diagnostic ? ["generated","noStrict"] : ["generated"],path);
  assert.deepEqual(row.modes,diagnostic ? ["sloppy"] : ["sloppy","strict"],path);
  assert.deepEqual(row.features,profile === "decoratorAccessor"
    ? ["decorators","class"] : ["class","decorators"],path);
  assert.equal(row.modes.length,plan.probes,path);
}

function rejected(path,source,plan,mode) {
  const strict = mode === "strict";
  const script = (strict ? '"use strict";\n' : "") + source;
  const line = plan.line + Number(strict);
  const excerpt = script.split("\n")[line - 1];
  assert.equal(excerpt[plan.col-1],plan.token,path);
  const expected = plan.token === "@"
    ? "Invalid or unexpected token"
    : "Unexpected identifier '$'";
  const label = path+" / "+mode;
  let failure;
  try {
    new Script(script,{filename:path,displayErrors:true});
  } catch (error) {
    failure = error;
  }
  assert.ok(failure instanceof SyntaxError,label);
  assert.equal(failure.message,expected,label);
  assert.deepEqual(failure.stack.split("\n",5),[
    path+":"+line,
    excerpt,
    " ".repeat(plan.col-1)+"^",
    "",
    "SyntaxError: "+expected
  ],label);
}

export function observeDecorator({row,source,profile},harness) {
  validateDecorator(row,profile);
  const plan = cases.get(row.path);
  assert.equal(sha256(source),plan.sha256,row.path);
  for (const [name,digest] of helpers) {
    const text = harness.get(name);
    assert.equal(typeof text,"string",name);
    assert.equal(sha256(text),digest,name);
  }
  for (const mode of row.modes) rejected(row.path,source,plan,mode);
  return row.modes.length;
}
