import { strict as assert } from 'node:assert';
import { createHash } from 'node:crypto';
import { readFileSync } from 'node:fs';
import { Script } from 'node:vm';

// Default extension-free locale. The reference data is Unicode 17.0.0, but
// the runtime need only agree for the actual TransformCase inputs in the file.
const tableHash = 'e6a6511981ac2574638f7333d2bbca1b0319615e5e846c3071357eb308b11e2c';
const root = 'test/built-ins/String/prototype/';
const wanted = new Map([
  [root + 'toLocaleLowerCase/Final_Sigma_U180E.js', ['lower', 6]],
  [root + 'toLocaleLowerCase/special_casing.js', ['lower', 102]],
  [root + 'toLocaleLowerCase/special_casing_conditional.js', ['lower', 15]],
  [root + 'toLocaleLowerCase/supplementary_plane.js', ['lower', 40]],
  [root + 'toLocaleUpperCase/special_casing.js', ['upper', 103]],
  [root + 'toLocaleUpperCase/supplementary_plane.js', ['upper', 40]],
]);

// This is the same generated data as in the Lean proof. Read the four
// disjoint range maps, independently of the source and its expectations.
let cache;
function tables() {
  if (cache) return cache;
  const bytes = readFileSync(new URL('../lean/ObjectStringCaseData.lean', import.meta.url));
  assert.equal(createHash('sha256').update(bytes).digest('hex'), tableHash);
  const src = bytes.toString('utf8');
  const part = (start, end, maps) => {
    const a = src.indexOf('def ' + start + ' : ');
    const b = src.indexOf('def ' + end + ' : ');
    assert.ok(a >= 0 && b > a);
    const section = src.slice(a, b);
    const nodes = maps
      ? /\(\.node (\d+) (\d+) (\d+) (true|false) (\[[\d, ]*\])/g
      : /\(\.node (\d+) (\d+)/g;
    const rows = Array.from(section.matchAll(nodes), ([, lo, hi, base, alt, tail]) =>
      maps ? { lo: +lo, hi: +hi, base: +base, even: alt === 'true', tail: JSON.parse(tail) }
           : { lo: +lo, hi: +hi });
    assert.ok(rows.length > 0);
    assert.equal(rows.length, section.split('(.node ').length - 1);
    rows.sort((x, y) => x.lo - y.lo);
    let previous = -1;
    for (const row of rows) {
      assert.ok(previous < row.lo && row.lo <= row.hi);
      previous = row.hi;
    }
    return point => rows.find(r => r.lo <= point && point <= r.hi);
  };
  cache = {
    lower: part('lowercase', 'uppercase', true),
    upper: part('uppercase', 'cased', true),
    cased: part('cased', 'ignorable', false),
    ignorable: part('ignorable', 'unicode', false),
  };
  return cache;
}

export function defaultCaseReference(direction, subject) {
  assert.ok(direction === 'lower' || direction === 'upper');
  assert.ok(typeof subject === 'string' && subject.length <= 1024);
  const data = tables();
  const points = Array.from(subject, point => point.codePointAt(0));
  const nearestCased = (i, step) => {
    for (i += step; i >= 0 && i < points.length; i += step) {
      if (!data.ignorable(points[i])) return !!data.cased(points[i]);
    }
    return false;
  };
  return points.map((point, i) => {
    if (direction === 'lower' && point === 0x03a3 &&
        nearestCased(i, -1) && !nearestCased(i, 1)) return '\u03c2';
    const row = data[direction](point);
    if (!row || row.even && (point - row.lo) % 2) return String.fromCodePoint(point);
    return String.fromCodePoint(row.base + (point - row.lo), ...row.tail);
  }).join('');
}

// The admitted ASCII notation uses only double-quoted strings and fixed
// four-digit escapes. Read the receiver, method and statement boundary.
// Neither the asserted result nor the diagnostic selects a reference value.
export function localeCaseInputs(body) {
  assert.ok(typeof body === 'string' && !/[^\t\n\r\x20-\x7e]/.test(body));
  const rows = [];
  const spaces = /(?:[\t\n\r ]|\/\/[^\n\r]*)*/y;
  const call = /assert\.sameValue\(\s*("(?:[^"\\\r\n]|\\u[\da-fA-F]{4})*")\.(toLocaleLowerCase|toLocaleUpperCase)\(\),\s*"(?:[^"\\\r\n]|\\u[\da-fA-F]{4})*",\s*"(?:[^"\\\r\n]|\\u[\da-fA-F]{4})*"\s*\);/y;
  for (let at = 0; ; at = call.lastIndex) {
    spaces.lastIndex = at;
    spaces.exec(body);
    if (spaces.lastIndex === body.length) break;
    call.lastIndex = spaces.lastIndex;
    const row = call.exec(body);
    assert.ok(row, 'unrecognized locale conversion at ' + spaces.lastIndex);
    rows.push([row[2] === 'toLocaleLowerCase' ? 'lower' : 'upper', JSON.parse(row[1])]);
  }
  assert.ok(rows.length);
  return rows;
}

// Only a fixed probe runs before the actual Script. Call each intrinsic with
// its primitive string receiver and no arguments, in appearance order.
const read = new Script('[' +
  'new Intl.DateTimeFormat().resolvedOptions().locale,' +
  'String.prototype.toLocaleLowerCase, String.prototype.toLocaleUpperCase' +
  ']');
export function localeUnicodeCounts(path) {
  const [direction,count] = wanted.get(path);
  return { lower:direction === "lower" ? count : 0, upper:direction === "upper" ? count : 0 };
}
export function observeLocaleUnicode(ctx, path, source) {
  const entry = wanted.get(path);
  assert.ok(entry, 'unknown locale conversion script');
  assert.equal(typeof source, 'string');
  const cut = source.indexOf('---*/');
  assert.ok(cut > 0 && source.indexOf('/*---') >= 0 && source.indexOf('/*---') < cut);
  const inputs = localeCaseInputs(source.slice(cut + 5));
  assert.equal(inputs.length, entry[1]);
  const [locale, lower, upper] = read.runInContext(ctx, { timeout: 1000 });
  assert.equal(locale, 'en-US');
  for (const [direction, subject] of inputs) {
    assert.equal(direction, entry[0]);
    const f = direction === 'lower' ? lower : upper;
    assert.equal(Reflect.apply(f, subject, []), defaultCaseReference(direction, subject));
  }
  return Object.freeze({
    locale,
    unicode: process.versions.unicode,
    lower: entry[0] === 'lower' ? inputs.length : 0,
    upper: entry[0] === 'upper' ? inputs.length : 0,
  });
}
