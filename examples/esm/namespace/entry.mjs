import * as store from "./store.js";

assert.sameValue(Object.getPrototypeOf(store), null);
assert.sameValue(store.__proto__, 7);
assert.sameValue(store.balance, 2);
assert.throws(TypeError, function () { store.balance = 3; });

const keys = ["balance", "__proto__"];
for (const key of keys) {
  assert.sameValue(Reflect.defineProperty(store, key, {}), true);
}
for (let i = 1; i < keys.length + 2; i++) {
  assert.throws(TypeError, function () { Object.freeze(store); });
}
assert.sameValue(Object.isFrozen(store), false);
