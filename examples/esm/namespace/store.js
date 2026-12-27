import * as self from "./store.js";

export let balance = 1;
export const __proto__ = 7;

var previous = Object.getOwnPropertyDescriptor(self, "balance");
balance = 2;
assert.sameValue(previous.value, 1);
assert.sameValue(self.balance, 2);
