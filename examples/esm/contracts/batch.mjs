import { guarded } from "./entry.mjs";

export function quotients(xs) {
  return xs.map(guarded);
}
