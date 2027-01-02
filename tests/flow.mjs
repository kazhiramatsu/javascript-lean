// Runtime observations are regression evidence. Only the independently
// constructed Flow goal can produce the kernel-checked report.
import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { readFileSync } from "node:fs";
import { sync } from "../scripts/flow-model.mjs";
import { relay as relayValue, failed as throwFromFinally } from "../examples/flow/conditions.mjs";
import { id } from "../examples/flow/identity.mjs";
import { install, receiver, reject } from "../examples/flow/install.mjs";
import { ratios } from "../examples/flow/map.mjs";
import { copy } from "../examples/flow/assign.mjs";
import { replace } from "../examples/flow/replace.mjs";
import { even, odd } from "../examples/flow/parity.mjs";
import { wait, retry } from "../examples/flow/partial.mjs";
import { ping } from "../examples/flow/ping.mjs";
import { pong } from "../examples/flow/pong.mjs";
import { unwind } from "../examples/flow/unwind.mjs";
import { bump, read, write } from "../examples/flow/bump.mjs";
import { makeCounter } from "../examples/flow/counter.mjs";
import { makeSum, sumTo } from "../examples/flow/sum.mjs";
import { captureThis, makeFunction, makeObject } from "../examples/flow/receiver.mjs";
import { inherited } from "../examples/flow/inherited.mjs";
import { privateItem } from "../examples/flow/privateitem.mjs";
import { relay } from "../examples/flow/relay.mjs";
import { twice, half, unsigned } from "../examples/flow/bits.mjs";
import { power, squared } from "../examples/flow/power.mjs";
import { maybe, owner as maybeOwner } from "../examples/flow/maybe.mjs";
import { limit, fallback, substitute } from "../examples/flow/fallback.mjs";
import { attached, detached, owner } from "../examples/flow/detached.mjs";
import { exact } from "../examples/flow/exact.mjs";
import { present } from "../examples/flow/present.mjs";
import { roundedKey } from "../examples/flow/roundedkey.mjs";
import { keyedInput } from "../examples/flow/keyedinput.mjs";
import { wrapFailure } from "../examples/flow/wrapfailure.mjs";
import { throughBound } from "../examples/flow/throughbound.mjs";
import { inheritedTraps } from "../examples/flow/inheritedtraps.mjs";
import { dispatch } from "../examples/flow/dispatch.mjs";
import { unpack } from "../examples/flow/construct.mjs";
import { defer, viaBound } from "../examples/flow/bound.mjs";
import { viaCall, viaApply, viaReflect } from "../examples/flow/forward.mjs";
import { count } from "../examples/flow/count.mjs";
import { get, set, raise, ignore } from "../examples/flow/accessors.mjs";
import { unguarded } from "../examples/flow/unguarded.mjs";
import { safe as linked } from "../examples/flow/linked.mjs";
import { safe, fromUnknown } from "../examples/flow/quotient.mjs";

const { declarations } = sync();
const report = JSON.parse(readFileSync(process.argv[2], "utf8"));
const digest = file => createHash("sha256").update(readFileSync(file)).digest("hex");
assert.equal(report.schema, "js-lean.flow-report/1");
assert.equal(report.profile, "flow-v1");
assert.equal(report.command, "check");
assert.equal(report.status, "proved");
assert.equal(report.ok, true);
assert.equal(report.sandboxed, false);
assert.equal(report.executedTrustedProof, true);
assert.match(report.trust, /without a sandbox/);
assert.equal(report.goal, "CheckedFlow.module_result");
assert.equal(report.prefixSafetyProved, true);
assert.equal(report.terminationProved, true);
assert.equal(report.sourceSha256, digest("examples/flow/quotient.mjs"));
assert.equal(report.proofSha256, digest("examples/flow/Quotient.lean"));
assert.match(report.modelSha256, /^[0-9a-f]{64}$/);
assert.equal(report.run.threads, 1);
assert.deepEqual(Object.keys(report.modelAudit).sort(), declarations.sort());
assert.deepEqual(Object.keys(report.proofAudit).sort(), [report.goal, "FlowInput.binding"]);
for (const deps of Object.values({ ...report.modelAudit, ...report.proofAudit })) {
  if (deps.length > 0) assert.deepEqual(deps, ["propext"]);
}

const batch = JSON.parse(readFileSync(process.argv[3], "utf8"));
const fixtures = ["Identity", "Conditions", "Quotient", "Replace", "Count", "Accessors", "Bump", "Assign", "Install", "Map", "Parity", "Unwind", "Counter", "Sum", "Receiver", "Forward", "Bound", "Construct", "Inherited", "PrivateItem", "Relay", "Dispatch", "InheritedTraps", "ThroughBound", "WrapFailure", "KeyedInput", "RoundedKey", "Present", "Exact", "Detached", "Fallback", "Maybe", "Power", "Bits", "Linked"];
assert.equal(batch.schema, "js-lean.flow-batch/1");
assert.equal(batch.command, "batch");
assert.equal(batch.ok, true);
assert.equal(batch.status, "proved");
assert.deepEqual(batch.summary, { total: fixtures.length, proved: fixtures.length, unknown: 0 });
assert.equal(batch.modelSha256, report.modelSha256);
assert.deepEqual(batch.modelAudit, report.modelAudit);
assert.equal(batch.run.threads, 1);
assert.equal(batch.cases.length, fixtures.length);
for (const [i, name] of fixtures.entries()) {
  const item = batch.cases[i];
  assert.equal(item.status, "proved");
  assert.equal(item.module, name.toLowerCase() + ".mjs");
  const graph = name === "Linked";
  assert.equal(item.prefixSafetyProved, true);
  assert.equal(item.terminationProved, true);
  assert.equal(item.goal, graph ? "CheckedFlow.graph_result" : report.goal);
  const files = graph ? [item.module, "ratio.mjs", "invoke.mjs"] : [item.module];
  assert.deepEqual(item.sources, files.map(module => ({
    module, sourceSha256: digest("examples/flow/" + module),
    sourceBytes: readFileSync("examples/flow/" + module).length,
  })));
  assert.equal(item.sourceSha256, digest("examples/flow/" + item.module));
  assert.equal(item.proofSha256, digest("examples/flow/" + name + ".lean"));
  assert.deepEqual(Object.keys(item.proofAudit).sort(), [item.goal, "FlowInput.binding"]);
  for (const deps of Object.values(item.proofAudit)) {
    if (deps.length) assert.deepEqual(deps, ["propext"]);
  }
  assert(item.inputMs >= 0 && item.proofMs >= 0);
}

const arbitrary = [undefined, null, true, false, 0, -0, NaN, Infinity, -Infinity,
  0n, 10n ** 200n, "", "\ud800", Symbol("x"), {}, id];
for (const x of arbitrary) {
  assert(Object.is(x, id(x)));
  assert(Object.is(x, relayValue.call(x, x)));
  let thrown = false;
  try {
    throwFromFinally.call(x, x);
  } catch (error) {
    thrown = true;
    assert(Object.is(error, x));
  }
  assert(thrown);
  if (typeof x === "bigint") assert.equal(twice(x), x);
  if (typeof x === "bigint") assert.equal(squared(x), x * x);
  assert(Object.is(maybeOwner.call(x, 0), x));
  assert.equal(maybe.call(x, null, 1), undefined);
  assert.equal(maybe.call(x, undefined, 1), undefined);
  assert(Object.is(limit.call(x, x, 0), x ?? Number.MAX_SAFE_INTEGER));
  assert(Object.is(fallback.call(x, x, 0), x ?? Infinity));
  for (const other of arbitrary) assert(Object.is(substitute(x, other), x ?? other));
  assert(Object.is(owner.call(x, 0), x));
  assert.equal(exact.call(x, x, 0), Number.isSafeInteger(x) ? BigInt(x) : null);
  assert.equal(present.call(x, x, 1), x !== null && x !== undefined);
  assert(Object.is(roundedKey.call(x, x, 0), x));
  const record = keyedInput.call(x, x, 0);
  assert.equal(record.order, "rhs-string");
  assert.deepEqual(Reflect.ownKeys(record), ["order", Symbol.toStringTag]);
  assert.deepEqual(Object.getOwnPropertyDescriptor(record, Symbol.toStringTag),
    { value: x, writable: true, enumerable: true, configurable: true });
  const failure = wrapFailure.call(x, x, 0);
  assert(failure instanceof TypeError);
  assert(failure.cause instanceof TypeError);
  assert.notEqual(failure, failure.cause);
  assert.equal(failure.message, "input");
  assert(Object.is(failure.input, x));
  assert.deepEqual(Object.getOwnPropertyDescriptor(failure, "cause"),
    { value: failure.cause, writable: true, enumerable: false, configurable: true });
  assert.equal(throughBound(x), true);
  assert.equal(throughBound.call(x, x, false), true);
  assert(Object.is(x, inheritedTraps(x)));
  assert(Object.is(x, inheritedTraps.call(x, x, true)));
  assert(Object.is(x, unpack(x)));
  assert(Object.is(x, inherited(x)));
  assert(Object.is(x, inherited.call(null, x, 42)));
  assert(Object.is(x, privateItem(x)));
  assert(Object.is(x, privateItem.call(x, x, null)));
  assert(Object.is(x, relay(x)));
  assert(Object.is(x, relay.call(x, x, null)));
  const item = dispatch.call(null, x, 42);
  assert(Object.is(x, item.item));
  assert.equal(typeof item.builder, "function");
  assert.equal(Object.getPrototypeOf(item), item.builder.prototype);
  assert.notEqual(item.builder, item.constructor);
  assert(Object.is(x, new item.builder(x).item));
}
assert.equal(inherited(), undefined);
assert.equal(privateItem(), undefined);
assert.equal(relay(), undefined);
for (const x of [0n, -1n, 1n, -3n, -4n, 7n, 2n ** 4200n, -(2n ** 4200n) - 1n]) {
  assert.equal(twice(x), x);
  const floor = x < 0n && x % 2n !== 0n ? x / 2n - 1n : x / 2n;
  assert.equal(half(x), floor);
  assert.throws(() => unsigned(x), TypeError);
}
for (const x of [-1n, -10n, -(10n ** 200n)]) assert.throws(() => power(x), RangeError);
for (const x of [0n, 1n, 2n, 3n, 10n ** 200n, 10n ** 200n + 1n])
  assert.equal(power(x), x % 2n === 0n ? 1n : -1n);
assert.equal(maybe(), undefined);
let maybeCalls = 1 + 3 * arbitrary.length;
for (const writable of [true, false]) {
  for (const enumerable of [true, false]) {
    for (const configurable of [true, false]) {
      for (const value of [maybeOwner, null, undefined]) {
        const descriptor = { value, writable, enumerable, configurable };
        const obj = Object.defineProperty({}, "f", descriptor);
        for (const receiver of arbitrary) {
          assert.equal(maybe.call(receiver, obj, 1), value == null ? undefined : obj);
          assert.deepEqual(Object.getOwnPropertyDescriptor(obj, "f"), descriptor);
          ++maybeCalls;
        }
      }
    }
  }
}
assert.equal(limit(), Number.MAX_SAFE_INTEGER);
assert.equal(fallback(), Infinity);
assert.equal(substitute(), undefined);
const fallbackCalls = 3 + arbitrary.length * (arbitrary.length + 2);
let detachedCalls = arbitrary.length;
for (const writable of [true, false]) {
  for (const enumerable of [true, false]) {
    for (const configurable of [true, false]) {
      const descriptor = { value: owner, writable, enumerable, configurable };
      const obj = Object.defineProperty({}, "f", descriptor);
      for (const receiver of arbitrary) {
        assert.equal(attached.call(receiver, obj, 1), obj);
        assert.equal(detached.call(receiver, obj, 1), undefined);
        assert.deepEqual(Object.getOwnPropertyDescriptor(obj, "f"), descriptor);
        detachedCalls += 2;
      }
    }
  }
}
assert.equal(exact(), null);
assert.equal(present(), false);
assert.equal(roundedKey(), undefined);
assert.equal(keyedInput()[Symbol.toStringTag], undefined);
assert.equal(wrapFailure().input, undefined);
assert.equal(throughBound(), true);
assert.equal(inheritedTraps(), undefined);
assert.equal(dispatch().item, undefined);
for (const x of arbitrary) {
  const box = Object.defineProperty({ other: 17 }, "x", { writable: true, value: null });
  Object.preventExtensions(box);
  assert(Object.is(x, replace(box, x)));
  assert(Object.is(box.x, x));
  assert.equal(box.other, 17);
  assert.equal(Object.getPrototypeOf(box), Object.prototype);
  assert.deepEqual(Object.getOwnPropertyDescriptor(box, "x"),
    { value: x, writable: true, enumerable: false, configurable: false });
}
const keys = ["7", "length", "__proto__", Symbol("data")];
for (const x of arbitrary) {
  for (const k of keys) {
    const source = { [k]: x };
    const target = Object.defineProperty({}, k, { writable: true });
    assert.equal(copy(target, source), target);
    assert(Object.is(target[k], x));
    assert.deepEqual(Object.getOwnPropertyDescriptor(target, k),
      { value: x, writable: true, enumerable: false, configurable: false });
    assert.equal(copy(source, source), source);
    assert(Object.is(source[k], x));
    const fixed = Symbol("fixed");
    Object.defineProperty(target, fixed, { value: 7 });
    source[fixed] = x;
    target[k] = null;
    assert.throws(() => copy(target, source), TypeError);
    assert(Object.is(target[k], x));
    assert.equal(target[fixed], 7);
  }
}
const installPrototypes = [null, Object.prototype, { x: 42 }, Object.freeze({ x: 93 })];
for (const proto of installPrototypes) {
  for (const input of arbitrary) {
    const box = Object.create(proto);
    box.saved = input;
    // Even undefined, NaN and signed zero can be thrown.
    assert.throws(() => install(box, input), value => Object.is(value, input));
    assert.equal(box.x, box);
    assert(Object.is(box.saved, input));
    assert.equal(Object.getPrototypeOf(box), proto);
    assert.deepEqual(Object.getOwnPropertyDescriptor(box, "x"),
      { get: receiver, set: reject, configurable: false, enumerable: false });
  }
}
const parent = Object.defineProperty({}, "x", {
  enumerable: true, configurable: true, get: raise, set: ignore,
});
const children = [parent, Object.create(parent), Object.create(Object.create(parent))];
for (const box of children) {
  assert.throws(() => get(box), thrown => thrown === box);
  for (const x of arbitrary) assert(Object.is(set(box, x), x));
  assert.equal(Object.hasOwn(box, "x"), box === parent);
}
const totals = [0n, 1n, 10n, 1234n];
for (const n of totals) assert.equal(count(n), n);
for (const n of [0n, 1n, 2n, 7n, 100n]) assert.equal(unwind(n), n);
const inputs = [0n, -1n, 1n, -5n, 7n, 121n, 10n ** 200n, -(10n ** 200n)];
for (const x of inputs) {
  const expected = x === 0n ? 0n : 120n / x;
  assert.equal(safe(x), expected);
  assert.equal(squared(x), x * x);
  assert.equal(linked(x), expected);
  if (x === 0n) assert.throws(() => unguarded(x), RangeError);
  else assert.equal(unguarded(x), expected);
}
const untyped = [...arbitrary, ...inputs, {
  [Symbol.toPrimitive]() { throw new Error("unexpected coercion"); },
}];
const unknownCases = [[], ...untyped.map(x => [x]), ...untyped.map(x => [x, id, 0n])];
for (const args of unknownCases) {
  const [x] = args;
  const expected = typeof x !== "bigint" ? null : x === 0n ? 0n : 120n / x;
  assert.equal(fromUnknown.call(parent, ...args), expected);
}
const prototypes = [null, {}, Object.create(null)];
for (const proto of prototypes) {
  for (const n of inputs) {
    const owner = Object.defineProperty(Object.create(proto), "x",
      { get: read, set: write, enumerable: true, configurable: true });
    for (const box of [owner, Object.create(owner), Object.create(Object.create(owner))]) {
      const initialProto = Object.getPrototypeOf(box);
      box.n = n;
      box.saved = box;
      Object.preventExtensions(box);
      assert.equal(bump(box), n);
      assert.equal(box.n, (n + 1n) * 2n);
      assert.equal(box.saved, box);
      assert.equal(Object.getPrototypeOf(box), initialProto);
      assert.equal(Object.hasOwn(box, "x"), box === owner);
      assert.equal(Object.isExtensible(box), false);
    }
  }
}
const depths = [0n, 1n, 2n, 7n, 10n, 99n, 256n];
const sum = makeSum();
for (const n of depths) {
  assert.equal(sum(n), n * (n + 1n) / 2n);
  assert.equal(sumTo(n), n * (n + 1n) / 2n);
  assert.equal(even(n), n % 2n === 0n);
  assert.equal(odd(n), n % 2n === 1n);
}
// The snippets below are checked-in regression inputs, never proof or user input.
const controls = [
  "FlowArrayTests", "FlowClosureTests", "FlowLexicalTests", "FlowFunctionDataTests",
  "FlowDeleteTests", "FlowOrdinaryTests", "FlowForwardTests", "FlowBoundTests", "FlowConstructTests",
  "FlowSuperTests", "FlowHeritageTests", "FlowHeritageBindingTests", "FlowHeritageParentTests",
  "FlowPrivateTests", "FlowPrivateInstallTests",
  "FlowProxyTests", "FlowProxyWriteTests", "FlowProxyKeyTests", "FlowProxyAssignTests", "FlowProxyProtoTests",
  "FlowProxyCallTests", "FlowProxyConstructTests", "FlowProxyBindTests",
  "FlowProxyParentTests", "FlowProxyParentWriteTests", "FlowProxyParentClassTests",
  "FlowInstanceTests", "FlowInstanceTrapTests",
  "FlowNativeErrorTests", "FlowErrorCreationTests", "FlowErrorSurfaceTests",
  "FlowCoercionTests", "FlowObjectTagTests", "FlowCoercionMathTests", "FlowCoercionKeyTests",
  "FlowNumeralTests", "FlowNumeralBadTests", "FlowPlusTests",
  "FlowLooseTests", "FlowEqualityHookTests",
  "FlowConversionTests", "FlowConversionHookTests",
  "FlowCommaTests", "FlowCommaEffectTests",
  "FlowGlobalValueTests", "FlowGlobalShadowTests",
  "FlowChainTests", "FlowChainCallTests", "FlowChainDeleteTests",
  "FlowPowerTests", "FlowPowerEffectsTests", "FlowPowerSyntaxTests",
  "FlowBitTests", "FlowBitEffectsTests", "FlowBitSyntaxTests",
].map(name =>
  readFileSync("tests/" + name + ".lean", "utf8")).join("\n");
let compared = 0;
const syntaxDifferences = [];
const superDifferences = [];
const descriptorDifferences = [];
const conversionDifferences = [];
// A read-modify-write keeps the converted [[ReferencedName]]. An engine
// converting twice may read "a" and write "b" or call the hook twice.
// Pin the exact source and both results to this diagnostic.
const repeatedKeys = new Map([
  ["keyscoerce_second_key", ["function go(){let i=0;const t={a:1,b:2};const k={toString(){return i++===0?'a':'b'}};t[k]+=4;return t.a*10+t.b}", 52, 15]],
  ["keyscoerce_update_count", ["function go(){let i=0;const t={x:3};const k={toString(){i++;return 'x'}};t[k]++;return i}", 1, 2]],
  ["keyscoerce_super_count", ["function go(){let i=0;const p={x:2};const k={toString(){i++;return 'x'}};const a={__proto__:p,f(){super[k]+=3}};a.f();return i}", 1, 2]],
]);
for (const [, name, quoted, result] of controls.matchAll(
  /^theorem (\w+) :\n    observe (".*") =\n      (.*?) := by kernel_(?:rfl|staged)$/gm,
)) {
  if (result.startsWith(".blocked ")) continue;
  const source = '"use strict";\n' + JSON.parse(quoted) + "\nreturn go();";
  if (result === ".parsedError") {
    // ECMA-262 15.4 requires one FormalParameter with no trailing comma.
    // Node 25.2.1 accepts this exact source. Keep the Lean rejection.
    if (name === "setter_trailing") {
      assert.equal(JSON.parse(quoted), "function go(){return {set x(a,){}}}");
      try {
        Function(source);
        syntaxDifferences.push(name);
        continue;
      } catch (err) {
        assert(err instanceof SyntaxError);
      }
    } else {
      assert.throws(() => Function(source), SyntaxError, name);
    }
    ++compared;
    continue;
  }
  const check = Function(source);
  if (repeatedKeys.has(name)) {
    const [program, expected, repeated] = repeatedKeys.get(name);
    assert.equal(JSON.parse(quoted), program);
    assert.equal(result, `.done (.ok (num ${expected}))`);
    const actual = check();
    if (actual === repeated) conversionDifferences.push([name, actual]);
    else {
      assert.equal(actual, expected, name);
      ++compared;
    }
    continue;
  }
  // ToPropertyDescriptor asks HasProperty, then Get starts at the
  // descriptor again. A has trap can change its prototype between them.
  if (name === "getter_rechecks") {
    assert.equal(JSON.parse(quoted), "function go(){let trace='';const p=new Proxy({},{has(t,k){trace=trace+k+'/';if(k==='value'){Object.setPrototypeOf(d,{value:8});return true}return false},get(t,k,r){if(k==='value'&&r===d){trace=trace+'get';return 9}throw 1}});const d=Object.create(p);const o={};Object.defineProperty(o,'x',d);if(trace==='enumerable/configurable/value/'&&o.x===8)return 8;if(trace==='enumerable/configurable/value/get'&&o.x===9)return 9;return 0}");
    assert.equal(result, ".done (.ok (num 8))");
    const observed = check();
    if (observed === 9) {
      descriptorDifferences.push([name, observed]);
      continue;
    }
    assert.equal(observed, 8);
    ++compared;
    continue;
  }
  // SuperProperty fixes the base when creating the reference, before the
  // RHS changes the home prototype. Keep both concrete V8 results distinct
  // from the specification, and bind each exception to just this source.
  if (name === "rhs_base") {
    assert.equal(JSON.parse(quoted), "function go(){let n=0;const a={__proto__:{set x(v){n=1}},f(){super.x=this.g()},g(){Object.setPrototypeOf(this,{set x(v){n=2}});return 4}};a.f();return n}");
    assert.equal(result, ".done (.ok (num 1))");
    const observed = check();
    if (observed === 2) {
      superDifferences.push([name, observed]);
      continue;
    }
    assert.equal(observed, 1);
    ++compared;
    continue;
  }
  if (name === "resolver_store") {
    assert.equal(JSON.parse(quoted), "function go(){const a={__proto__:{x:3},f(){return super.x+=this.g()},g(){Object.setPrototypeOf(this,null);return 1}};return a.f()===4&&a.x===4}");
    assert.equal(result, ".done (.ok (flag true))");
    try {
      assert.equal(check(), true);
    } catch (err) {
      assert(err instanceof TypeError);
      superDifferences.push([name, err.name]);
      continue;
    }
    ++compared;
    continue;
  }
  // In SuperCall, GetSuperConstructor precedes ArgumentListEvaluation.
  // Pack two calls into decimal digits so that a different choice of parent
  // on either call cannot pass as the known ordering discrepancy.
  if (name === "parent_first") {
    assert.equal(JSON.parse(quoted), "function go(){class A{constructor(){this.x=1}}class C{constructor(){this.x=2}}class B extends A{constructor(){super(Object.setPrototypeOf(B,C))}}const b=new B();return b.x*10+new B().x}");
    assert.equal(result, ".done (.ok (num 12))");
    const observed = check();
    if (observed === 22) {
      superDifferences.push([name, observed]);
      continue;
    }
    assert.equal(observed, 12);
    ++compared;
    continue;
  }
  if (result === ".done (.error .typeError)") assert.throws(check, TypeError, name);
  else if (result === ".done (.error .referenceError)") assert.throws(check, ReferenceError, name);
  else if (result === ".done (.error .rangeError)") assert.throws(check, RangeError, name);
  else if (result === ".done (.error .syntaxError)") assert.throws(check, SyntaxError, name);
  else {
    assert.equal(result, ".done (.ok (flag true))", name);
    assert.doesNotThrow(() => assert.equal(check(), true, name), name);
  }
  ++compared;
}
assert.equal(compared + conversionDifferences.length + syntaxDifferences.length + superDifferences.length + descriptorDifferences.length, 1752);
console.log("Flow conversion differences", conversionDifferences);
console.log("Flow super differences", superDifferences);
console.log("Flow descriptor differences", descriptorDifferences);
if (process.versions.node === "25.2.1") {
  assert.deepEqual(syntaxDifferences, ["setter_trailing"]);
  assert.deepEqual(descriptorDifferences, [["getter_rechecks", 9]]);
  assert.deepEqual(conversionDifferences, [
    ["keyscoerce_second_key", 15],
    ["keyscoerce_update_count", 2],
    ["keyscoerce_super_count", 2],
  ]);
  assert.deepEqual(superDifferences, [["rhs_base", 2], ["resolver_store", "TypeError"], ["parent_first", 22]]);
}
console.log("Flow syntax differences", syntaxDifferences);
let forwardCalls = 0;
for (const x of inputs) {
  const bound = defer(x);
  assert.equal(bound.name, "bound quotient");
  assert.equal(bound.length, 0);
  assert.equal(Object.hasOwn(bound, "prototype"), false);
  for (const run of [
    () => viaBound(x),
    () => bound(),
    () => bound.call({}, 19n),
    () => bound.bind(8n, 5n)(),
    () => viaCall(x),
    () => viaApply([x]),
    () => viaApply(Object.create({ length: 1, 0: x })),
    () => viaReflect({ length: 1, 0: x }),
    () => viaReflect(Object.create({ length: 1, 0: x })),
  ]) {
    if (x === 0n) assert.throws(run, RangeError);
    else assert.equal(run(), 120n / x);
    ++forwardCalls;
  }
}
let receiverCalls = 0;
for (const creator of arbitrary) {
  const a = captureThis.call(creator);
  const f = makeFunction.call(creator);
  const o = makeObject.call(creator);
  assert.equal(o.pick(), o);
  assert.equal(f.prototype.constructor, f);
  assert.equal(Object.hasOwn(o.pick, "prototype"), false);
  for (const supplied of arbitrary) {
    assert(Object.is(a.call(supplied, 0), creator));
    assert(Object.is(f.call(supplied, 0), supplied));
    assert(Object.is(o.pick.call(supplied, 0), supplied));
    receiverCalls += 3;
  }
}
let counterCalls = 0;
for (const seed of inputs) {
  const a = makeCounter(seed);
  const b = makeCounter(seed, -1n);
  assert.notEqual(a, b);
  for (let k = 1n; k <= 32n; k++) {
    assert.equal(a.call(parent, seed, k), seed + k);
    if (k % 4n === 0n) assert.equal(b(), seed + k / 4n);
    counterCalls += k % 4n === 0n ? 2 : 1;
  }
}
const cases = [[], Array(4), [, 2n, , -3n], inputs.slice(1), [1n, , , ], [3n, -2n]];
for (const xs of cases) {
  const before = xs.slice();
  const ys = ratios(xs);
  assert.notEqual(ys, xs);
  assert.deepEqual(xs, before);
  assert.equal(ys.length, xs.length);
  for (let k = 0; k < xs.length; ++k) {
    assert.equal(Object.hasOwn(ys, k), Object.hasOwn(xs, k));
    if (Object.hasOwn(xs, k)) assert.equal(ys[k], 120n / xs[k]);
  }
}
assert.throws(() => ratios([2n, , 0n]), RangeError);
assert.throws(() => ratios([2n, 3]), TypeError);
// Identity, ordinary construction and two calls to each class example.
const argumentCalls = 6 * arbitrary.length + 2;
// relay and inheritedTraps each run twice, then dispatch and its returned constructor.
const proxyCalls = 6 * arbitrary.length + 3;
const membershipCalls = 2 * arbitrary.length + 1;
const catchCalls = arbitrary.length + 1;
const keyCalls = 2 * (arbitrary.length + 1);
const revokedArgument = Proxy.revocable({}, {});
revokedArgument.revoke();
assert.equal(present(revokedArgument.proxy), true);
assert.equal(present({ [Symbol.toPrimitive]() { throw new Error("unreachable"); } }), true);
const presentCalls = arbitrary.length + 3;
assert.equal(exact(revokedArgument.proxy), null);
assert.equal(exact({ get valueOf() { throw new Error("unreachable"); } }), null);
const boundaries = [
  -0, 1, -1, Number.MIN_SAFE_INTEGER, Number.MAX_SAFE_INTEGER,
  -(2 ** 53), 2 ** 53, Number.MIN_VALUE, -0.5, Number.NaN, Number.POSITIVE_INFINITY,
];
for (const x of boundaries)
  assert.equal(exact(x), Number.isSafeInteger(x) ? BigInt(x) : null);
const exactCalls = arbitrary.length + 3 + boundaries.length;
// Exercise only the terminating domains. The Lean proofs independently
// characterize divergence with unbounded resources.
const divisors = inputs.filter(x => x !== 0n);
for (const x of divisors) {
  assert.equal(wait(x), 120n / x);
  assert.equal(retry(x), 120n / x);
}
for (const n of depths) {
  assert.equal(ping(n), 0n);
  assert.equal(pong(n), 0n);
}
const partialCalls = 2 * (divisors.length + depths.length);
const observations = partialCalls + 2 * arbitrary.length + compared + proxyCalls + membershipCalls + catchCalls + keyCalls + presentCalls + exactCalls + detachedCalls + maybeCalls + fallbackCalls + argumentCalls + forwardCalls + receiverCalls + counterCalls + cases.length + 2 + installPrototypes.length * arbitrary.length + 3 * arbitrary.length * keys.length + 4 * depths.length + 3 * prototypes.length * inputs.length + unknownCases.length + 2 * arbitrary.length + 2 * inputs.length + totals.length + children.length * (1 + arbitrary.length);
console.log("Flow", declarations.length, "kernel audit entries,", observations, "Node observations,", report.run);
console.log("Batch", batch.summary, batch.run, batch.cases.map(({module,inputMs,proofMs}) => ({module,inputMs,proofMs})));
