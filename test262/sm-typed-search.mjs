import assert from "node:assert/strict";
import { makeObserver, sameChecks } from "./try-flow.mjs";

const cases = new Map([
  ["test/staging/sm/TypedArray/indexOf-never-returns-negative-zero.js",{"sha256":"cd985eb7230886eb359cecefef9bd5157ed0a77d2ca29dc02c22a9bf8f8878e8","kind":"indexOf","probes":1,"profile":"smTypedSearch"}],
  ["test/staging/sm/TypedArray/lastIndexOf-never-returns-negative-zero.js",{"sha256":"885380b77e457c69444b8a28116543955ec7698faae63644f2659dfaa1daa8e4","kind":"lastIndexOf","probes":1,"profile":"smTypedSearch"}],
]);

export const smTypedSearch = makeObserver(cases, (ctx, { path }, mode, spec) => {
  const proto = Object.getPrototypeOf(ctx.Uint8Array.prototype);
  const length = Object.getOwnPropertyDescriptor(proto, "length").get;
  const checks = sameChecks(ctx, path, [[+0, +0]]);
  let receiver;
  proto[spec.kind] = new Proxy(proto[spec.kind], {
    apply(target, self, args) {
      assert.equal(receiver, undefined, path);
      receiver = self;
      assert.equal(self, ctx.ta, path);
      assert.equal(Object.getPrototypeOf(self), ctx.Uint8Array.prototype, path);
      assert.equal(Reflect.apply(length, self, []), 1, path);
      assert.equal(self[0], 17, path);
      assert.deepEqual([...args], [17, -0], path);
      const result = Reflect.apply(target, self, args);
      assert.ok(Object.is(result, +0), path);
      return result;
    }
  });
  return result => {
    checks();
    assert.equal(result, undefined, path);
    assert.ok(receiver, path);
    assert.equal(ctx.ta, receiver, path);
    assert.equal(Reflect.apply(length, receiver, []), 1, path);
    assert.equal(receiver[0], 17, path);
  };
});
