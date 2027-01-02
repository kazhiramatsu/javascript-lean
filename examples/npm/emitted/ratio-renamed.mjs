// examples/npm/guarded/internal/math.mjs
function t(r) {
  return 42n / r;
}

// examples/npm/guarded/src/share.mjs
function e(r) {
  return r && t(r);
}

// examples/npm/guarded/index.js
function a(r) {
  return e(r);
}
export {
  a as default,
  a as ratio
};
