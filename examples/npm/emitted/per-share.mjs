// examples/npm/guarded/internal/math.mjs
function t(r) {
  return 42n / r;
}

// examples/npm/guarded/src/share.mjs
function n(r) {
  return r && t(r);
}
export {
  n as perShare
};
