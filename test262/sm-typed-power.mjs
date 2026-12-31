import assert from "node:assert/strict";
import { Script } from "node:vm";
import { scriptContext } from "./realm.mjs";
import { sha256 } from "./inventory.mjs";
import { shell } from "./sm-typed-shell.mjs";
import { observeClassThrows } from "./sm-class-loop.mjs";

const cases = new Map([
  ["test/staging/sm/TypedArray/constructor-byteoffsets-bounds.js",{"sha256":"8ead6aa2d7f1b0f98328656ccc9a024e2fcdfa8499ee43c8726a758de2f0c1f4","kind":"approximation","probes":160,"profile":"smTypedPower"}],
]);

const helpers = new Map([
  ["assert.js", "206e274ca325eb8a652e3911c3fbd090e2480d11ed7579dc17a5d17a2360ed48"],
  ["sta.js", "1930c54af79455c484799f43e9a28e2b2f15c40d0917c9941ca54e26db243f35"],
  ["sm/non262-TypedArray-shell.js", "3798d277ac8f105b65ad26602b500b497af7f3361fd14a169c58a601c605bb2e"],
]);

export const smTypedPowerPaths = [...cases.keys()];
export function smTypedPowerProfile(path) {
  return cases.get(path)?.profile;
}
export function validateSmTypedPower(row, profile) {
  const { path } = row;
  assert.equal(profile, "smTypedPower", path);
  assert.equal(smTypedPowerProfile(path), profile, path);
  assert.equal(row.sha256, cases.get(path).sha256, path);
  assert.deepEqual([row.phase, row.type, row.modes, row.flags, row.features, row.includes, row.harness],
    ["positive", null, ["sloppy", "strict"], [], [], ["sm/non262-TypedArray-shell.js"], [...helpers.keys()]], path);
}

const timeout = 1000;
const targets = [2147483648,4294967296];

function create(row,harness) {
  const ctx = scriptContext({ codeGeneration: { strings: false, wasm: false } });
  for (const name of row.harness) new Script(harness.get(name), {filename:name}).runInContext(ctx, {timeout});
  return ctx;
}

function powers(ctx,path) {
  const measured = new Script("[2 ** 31, 2 ** 32]").runInContext(ctx, {timeout});
  assert.deepEqual([...measured], targets, path);
}

function probes(width) {
  const offsets = targets.flatMap(n => [[n-width],[n-1],[n],[n+1],[n+width]]);
  const lengths = targets.flatMap(n => [[0,n-1],[0,n],[0,n+1]]);
  return offsets.concat(lengths);
}

function monitor(ctx,path) {
  const { native } = shell(ctx,path);
  const bufferProto = ctx.ArrayBuffer.prototype;
  const length = Object.getOwnPropertyDescriptor(bufferProto,"byteLength").get;
  const detached = Object.getOwnPropertyDescriptor(bufferProto,"detached").get;
  const count = cases.get(path).probes;
  let active = -1, called = 0, widthRead = false, receiver;
  const errors = new Set();
  const valid = () => {
    assert.equal(Object.getPrototypeOf(receiver), bufferProto, path);
    assert.equal(Reflect.apply(length, receiver, []), 0, path);
    assert.equal(Reflect.apply(detached, receiver, []), false, path);
  };
  // In this second realm relay each actual argument list to its concrete
  // intrinsic constructor with the same intrinsic as newTarget.
  const observed = new ctx.Array(native.length);
  for (let i=0; i<native.length; i++) {
    const ctor = native[i], width = ctor.BYTES_PER_ELEMENT, expected = probes(width);
    const wrapper = new Proxy(ctor, {
      get(fn, property, self) {
        assert.equal(self, wrapper, path);
        assert.equal(property, "BYTES_PER_ELEMENT", path);
        assert.equal(Math.floor(active/16), i, path);
        assert.equal(widthRead, false, path);
        widthRead = true;
        return Reflect.get(fn,property,self);
      },
      construct(fn, args, nt) {
        assert.equal(nt, wrapper, path);
        assert.equal(called, active, path);
        assert.equal(Math.floor(active/16), i, path);
        const j = active % 16;
        assert.equal(widthRead, [0,4,5,9].includes(j), path);
        widthRead = false;
        receiver ??= args[0];
        assert.equal(args[0], receiver, path);
        valid();
        assert.deepEqual([...args].slice(1), expected[j], path);
        called++;
        try {
          return Reflect.construct(fn,args,fn);
        } catch (error) {
          assert.equal(Object.getPrototypeOf(error), ctx.RangeError.prototype, path);
          assert.ok(!errors.has(error), path);
          errors.add(error);
          valid();
          throw error;
        }
      },
    });
    observed[i] = wrapper;
  }
  ctx.typedArrayConstructors = Object.freeze(observed);
  const caught = observeClassThrows(ctx,path,Array(count).fill(ctx.RangeError),(_,i) => {
    assert.equal(i, called, path);
    assert.equal(errors.size, called, path);
    active = i;
  });
  return () => {
    caught();
    assert.equal(called, count, path);
    assert.equal(errors.size, count, path);
    assert.equal(widthRead, false, path);
    assert.equal(new Script("ab").runInContext(ctx,{timeout}), receiver, path);
    valid();
  };
}

export function observeSmTypedPower({row,source,profile},harness) {
  validateSmTypedPower(row,profile);
  const { path } = row;
  assert.equal(sha256(source), row.sha256, path);
  for (const [name,digest] of helpers) assert.equal(sha256(harness.get(name)),digest,name);
  for (const mode of row.modes) {
    const script = new Script((mode === "strict" ? '"use strict";\n' : "") + source, { filename:path });
    const fresh = create(row,harness);
    assert.equal(script.runInContext(fresh,{timeout}), undefined, path);
    powers(fresh,path);
    const ctx = create(row,harness);
    powers(ctx,path);
    const finish = monitor(ctx,path);
    assert.equal(script.runInContext(ctx,{timeout}), undefined, path);
    finish();
  }
  return row.modes.length;
}
