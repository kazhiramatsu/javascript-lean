import { starting } from "./entry.js";

export const initial = starting;
export let balance = 1;
export function update() {
  balance = 2;
  return 1;
}
