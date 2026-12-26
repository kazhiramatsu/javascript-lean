// Only the fixed JS expressions below are evaluated. The test does not
// load a user program. Malformed syntax is compiled but never executed.
import { strict as assert } from "node:assert";
import { Script } from "node:vm";

const cases = [];
const counts = { sequences: 0, literals: 0, syntaxErrors: 0, malformedUtf8: 0 };
const suffix = "; next(Ω)";
const octets = s => [...Buffer.from(s, "utf8")];
function observation(s, rest = "") {
  const ids = Array.from({ length: s.length + 2 }, (_, i) => i);
  const units = Array.from({ length: s.length }, (_, i) => s.charCodeAt(i));
  const own = ids.map(i => Object.hasOwn(Object(s), i) ? [s[i].charCodeAt(0)] : null);
  const points = ids.map(i => s.codePointAt(i) ?? null);
  return [units, s.length, Boolean(s), s === "", s === "😀", s === "é", own, points, octets(rest)];
}
function add(kind, data, expected, category) {
  counts[category]++;
  cases.push({ line: [kind, ...data].join(" "), expected });
}

// Boundaries on each side of the surrogate intervals, plus NUL and ASCII.
function units(prefix, depth) {
  add("T", prefix, observation(String.fromCharCode(...prefix)), "sequences");
  if (depth > 0) {
    for (const unit of [0, 65, 0xD7FF, 0xD800, 0xDBFF, 0xDC00, 0xDFFF, 0xE000, 0xFFFF]) {
      units([...prefix, unit], depth - 1);
    }
  }
}
units([], 3);

// Capture the exact literal spelling, including escapes, from source.
const literals = [
  () => "",
  () => '',
  () => "abc",
  () => 'a"b',
  () => "a'b",
  () => '\u0027\'"',
  () => "\"\\\x22",
  () => "\0",
  () => "\0x",
  () => "\b\f\n\r\t\v",
  () => "\q\z\/\_",
  () => "\é\😀",
  () => '\x00\x7f\x80\xff',
  () => '\uD800',
  () => '\uDFFF',
  () => "\uD83D\uDE00",
  () => "\uDE00\uD83D",
  () => '\u{D800}',
  () => '\u{1F600}',
  () => "\u{000000000000000010FFFF}",
  () => '😀',
  () => "é日😀",
  () => "e\u0301",
  () => "a\
b",
];
for (const f of literals) {
  const source = f.toString().slice("() => ".length);
  assert(/^["']/.test(source) && source.at(-1) === source[0], source);
  add("L", octets(source + suffix), observation(f(), suffix), "literals");
}

// Raw separators are characters. With a backslash they continue a line.
for (const [spelling, result] of [
  ['"a\\\rb"', "ab"], ['"a\\\r\nb"', "ab"],
  ['"a\u2028\u2029b"', "a\u2028\u2029b"], ['"a\\\u2028\\\u2029b"', "ab"],
  ['"a\0b"', "a\0b"], ['"a\tb"', "a\tb"],
  ['"\u007F\u0080\u07FF\u0800\uD7FF\uE000\uFFFF\u{10000}\u{10FFFF}"',
    "\u007F\u0080\u07FF\u0800\uD7FF\uE000\uFFFF\u{10000}\u{10FFFF}"],
]) {
  // These strings are fixed here and never come from files or arguments.
  const actual = new Script('"use strict"; (' + spelling + ');').runInNewContext();
  assert.equal(actual, result);
  add("L", octets(spelling + suffix), observation(actual, suffix), "literals");
}

for (const source of [
  '"\\01"', '"\\07"', '"\\08"', '"\\09"', '"\\1"', '"\\7"', '"\\8"', '"\\9"',
  '"\\x"', '"\\x4"', '"\\xG0"', '"\\u"', '"\\u000"', '"\\u000Z"',
  '"\\u{}"', '"\\u{110000}"', '"\\u{0x1}"', '"\\u{1F600"', '"\\u{ 41}"',
  '"a\nb"', '"a\rb"', '"a\r\nb"', '"unterminated', "'mismatch\"", '"\\',
]) {
  assert.throws(() => new Script('"use strict"; (' + source + ');'), SyntaxError, source);
  add("L", octets(source), null, "syntaxErrors");
}
const decoder = new TextDecoder("utf-8", { fatal: true });
for (const bytes of [
  [0x80], [0xc0, 0x80], [0xc1, 0xbf], [0xc2], [0xc3, 0x41],
  [0xe0, 0x80, 0x80], [0xed, 0xa0, 0x80], [0xed, 0xbf, 0xbf], [0xe0, 0xa0],
  [0xf0, 0x80, 0x80, 0x80], [0xf0, 0x90, 0x80], [0xf4, 0x90, 0x80, 0x80],
  [0xf5, 0x80, 0x80, 0x80], [0xff], [0x5c, 0xc0, 0x80],
]) {
  assert.throws(() => decoder.decode(Uint8Array.from(bytes)), TypeError);
  add("L", [34, ...bytes, 34], null, "malformedUtf8");
}

export function compareText(run) {
  const actual = run("TextCases", cases.map(c => c.line));
  assert.equal(actual.length, cases.length);
  for (const [index, { line, expected }] of cases.entries()) {
    assert.deepEqual(JSON.parse(actual[index]), expected, "Text mismatch for " + line);
  }
  return { ...counts, matches: cases.length };
}
