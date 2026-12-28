import assert from "node:assert/strict";
import { Script } from "node:vm";
import { scriptContext } from "./realm.mjs";

const pathPattern = /^test\/intl402\/Temporal\/(PlainDate|PlainDateTime|PlainYearMonth|ZonedDateTime)\/prototype\/(daysInYear|monthsInYear|inLeapYear)\/basic-(buddhist|coptic|ethioaa|ethiopic|gregory|indian|islamic-civil|islamic-tbla|japanese|persian|roc)\.js$/;
export const isCalendarLoop = path => pathPattern.test(path);

const trace = new Script(`(() => {
  const values = [];
  const same = assert.sameValue;
  assert.sameValue = function (actual, expected, ...rest) {
    values.push([year, actual, expected]);
    return Reflect.apply(same, this, [actual, expected, ...rest]);
  };
  return values;
})()`);

// The uninstrumented run is mandatory. A second realm witnesses the
// iteration count, exclusive upper bound and original assertion arguments.
export function observeYears(row, source, script, original, helpers) {
  const path = row.path;
  const [, kind, property, calendar] = path.match(pathPattern);
  const loop = source.match(/\bfor\s*\(\s*var\s+year\s*=\s*(\d+)\s*;\s*year\s*<\s*(\d+)\s*;\s*year\+\+\s*\)/);
  assert.ok(loop, path);
  const first = Number(loop[1]), stop = Number(loop[2]);
  assert.ok(first < stop && stop - first <= 128 && stop <= 10000, path);
  assert.ok(source.includes("Temporal." + kind + ".from(") && source.includes("date." + property + ","), path);
  assert.equal(new Script("calendar").runInContext(original, { timeout:1000 }), calendar, path);
  assert.equal(new Script("year").runInContext(original, { timeout:1000 }), stop, path);
  const ctx = scriptContext({ codeGeneration:{ strings:false, wasm:false } });
  for (const name of row.harness) helpers.get(name).runInContext(ctx, { timeout:1000 });
  const values = trace.runInContext(ctx, { timeout:1000 });
  script.runInContext(ctx, { timeout:1000 });
  assert.equal(values.length, stop - first, path);
  for (let i = 0; i < values.length; i++) {
    const [year, actual, expected] = values[i];
    assert.equal(year, first + i, path);
    assert.equal(typeof actual, property === "inLeapYear" ? "boolean" : "number", path);
    assert.ok(Object.is(actual, expected), path);
  }
}
