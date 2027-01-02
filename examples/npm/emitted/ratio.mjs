// examples/npm/guarded/internal/math.mjs
function split(x) {
  return 42n / x;
}

// examples/npm/guarded/src/share.mjs
function perShare(x) {
  return x && split(x);
}

// examples/npm/guarded/index.js
function split2(x) {
  return perShare(x);
}
export {
  split2 as default,
  split2 as ratio
};
