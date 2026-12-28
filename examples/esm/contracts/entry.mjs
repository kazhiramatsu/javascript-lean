import { quotient as divide } from "./math.mjs";

export function guarded(x) {
  return x && divide(x);
}
