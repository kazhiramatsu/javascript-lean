import { pong as next } from "./pong.mjs";

export function ping(x) {
  if (x === 0n) { return 0n; }
  return next(x - 1n);
}
