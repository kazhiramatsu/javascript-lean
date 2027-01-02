import { subtotal } from "./subtotal.mjs";

export const quote = (unit, count) => {
  const gross = subtotal(unit, count);
  return gross - 4n + 2n;
};
