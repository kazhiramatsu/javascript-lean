import assert from "node:assert/strict";
import { Script } from "node:vm";

// Exact receiver texts after ToString. The reference values below use
// only integer arithmetic. Neither expected operands from a test nor a
// second engine casing method participate in computing them.
const common = ["","true","false","GnulLuNa","-Infinity","NaN","Infinity","Hello, WoRlD!","1","undefined","I","i"];
const lower = ["AB","BJ","/ABC/"];
const upper = ["Ab","bj","/abc/"];

export const localeASCII = Object.freeze({
  lower: Object.freeze([...common, ...lower]),
  upper: Object.freeze([...common, ...upper]),
});

function convert(text, lower) {
  let out = "";
  for (let pos = 0; pos < text.length; ++pos) {
    let n = text.charCodeAt(pos);
    assert.ok(n < 128, "expected an ASCII case table entry");
    if (lower && n >= 65 && n <= 90) n += 32;
    if (!lower && n >= 97 && n <= 122) n -= 32;
    out += String.fromCharCode(n);
  }
  return out;
}

// Only the fixed table above is interpolated. This runs before any
// harness or case code, in the same fresh context as the later Script.
const observe = new Script(`(() => {
  const lower = ${JSON.stringify(localeASCII.lower)};
  const upper = ${JSON.stringify(localeASCII.upper)};
  return {
    locale: new Intl.DateTimeFormat().resolvedOptions().locale,
    lower: lower.map(text => text.toLocaleLowerCase()),
    upper: upper.map(text => text.toLocaleUpperCase()),
  };
})()`, { filename: "locale-ascii-observation.js" });

export function observeLocaleASCII(ctx) {
  const data = observe.runInContext(ctx, { timeout: 1000 });
  assert.equal(data.locale, "en-US", "expected the en-US default locale");
  for (const direction of ["lower", "upper"]) {
    const rows = localeASCII[direction];
    const actual = data[direction];
    assert.ok(Array.isArray(actual));
    assert.equal(actual.length, rows.length);
    for (let i = 0; i < rows.length; ++i) {
      assert.equal(actual[i], convert(rows[i], direction === "lower"),
        `locale case ${direction} for ${JSON.stringify(rows[i])}`);
    }
  }
  return Object.freeze({
    locale: data.locale,
    unicode: process.versions.unicode,
    lower: data.lower.length,
    upper: data.upper.length,
  });
}
