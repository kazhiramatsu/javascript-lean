import { ping as next } from "./ping.mjs";

export function pong(x) {
  if (x === 0n) { return 0n; }
  return next(x - 1n);
}
