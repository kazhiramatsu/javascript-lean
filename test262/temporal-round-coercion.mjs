import { observeIncrement } from "./temporal-coercion.mjs";

const pattern = /^test\/built-ins\/Temporal\/(Duration|Instant|PlainDateTime|PlainTime|ZonedDateTime)\/prototype\/round\/roundingincrement-wrong-type\.js$/;

export function roundCoercionSite(path) {
  const match = pattern.exec(path);
  if (!match) return;
  return {family:match[1],method:"round",features:["Temporal"],profile:"temporalRoundCoercion",
    compareFirst:match[1]==="ZonedDateTime"};
}

export function observeRoundCoercion({path},script,ctx) {
  observeIncrement(path,script,ctx,roundCoercionSite(path));
}
