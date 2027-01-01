import { quotient as inverse } from "./ratio.mjs";
import { apply } from "./invoke.mjs";

export function safe(x) {
  if (x === 0n) { return 0n; }
  return apply(inverse, x);
}
