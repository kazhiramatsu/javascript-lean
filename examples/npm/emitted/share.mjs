// examples/npm/typescript/share.ts
var divide = (x) => 42n / x;
var share = (x) => x && divide(x);
export {
  share
};
