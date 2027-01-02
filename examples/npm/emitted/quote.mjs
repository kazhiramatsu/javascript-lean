// examples/npm/quote/subtotal.mjs
var subtotal = (unit, count) => unit * count;

// examples/npm/quote/index.js
var quote = (unit, count) => {
  const gross = subtotal(unit, count);
  return gross - 4n + 2n;
};
export {
  quote
};
