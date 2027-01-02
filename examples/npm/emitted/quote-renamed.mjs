// examples/npm/quote/subtotal.mjs
var r = (t, o) => t * o;

// examples/npm/quote/index.js
var u = (t, o) => {
  const s = r(t, o);
  return s - 4n + 2n;
};
export {
  u as quote
};
