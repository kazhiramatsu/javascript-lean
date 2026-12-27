import assert from "node:assert/strict";
import { Script } from "node:vm";
import extra from "./identifier-additions.json" with { type: "json" };

export const unicodeShape = row =>
  /^test\/language\/identifiers\/(?:part|start)-unicode-\d+\.\d+\.\d+(-class)?(?:-escaped)?\.js$/.exec(row.path);

export function validateUnicode(row) {
  const shape = unicodeShape(row);
  assert.ok(shape, row.path);
  assert.equal(row.phase, "positive", row.path);
  assert.equal(row.type, null, row.path);
  assert.deepEqual(row.flags, [], row.path);
  assert.deepEqual(row.includes, [], row.path);
  assert.deepEqual(row.harness, ["assert.js", "sta.js"], row.path);
  assert.deepEqual(row.modes, ["sloppy", "strict"], row.path);
  assert.deepEqual(row.features, shape[1] ? ["class", "class-fields-private"] : [], row.path);
}

// Decode the spelling independently of the Lean interval proposal. This is
// used only to inspect a fresh VM context after the proof has succeeded.
function spelling(word) {
  return word.replace(/\\u(?:\{([0-9A-Fa-f]{1,6})\}|([0-9A-Fa-f]{4}))/gu,
    (_, braced, fixed) => String.fromCodePoint(Number.parseInt(braced ?? fixed, 16)));
}

function decode(word) {
  const text = spelling(word);
  assert.match(text, /^(?:\p{ID_Start}|_[\p{ID_Continue}\u200c\u200d]+)$/u);
  return text;
}

export function declarations(row, body) {
  const fields = Boolean(unicodeShape(row)?.[1]);
  assert.equal(body.startsWith("\n\nclass _ {\n"), fields);
  const pattern = fields ? /^  #([^;\r\n]+);$/gmu : /^var ([^;\r\n]+);$/gmu;
  const names = Array.from(body.matchAll(pattern), ([, raw]) => decode(raw));
  assert.ok(names.length > 0, row.path);
  assert.equal(names.length, new Set(names).size, row.path);
  const part = row.path.includes("/part-unicode-");
  assert.ok(names.every(x => x.startsWith("_") === part), row.path);
  if (part) assert.equal(names.length, 1, row.path);
  return { fields, names };
}

function inspectGlobals(ctx, row, bindings) {
  const before = Reflect.ownKeys(ctx);
  const old = new Set(before);
  const keys = bindings.map(([key]) => key);
  assert.equal(keys.length, new Set(keys).size, row.path);
  assert.ok(Reflect.isExtensible(ctx));
  for (const key of keys) assert.ok(!(key in ctx), key);
  return () => {
    const after = Reflect.ownKeys(ctx);
    assert.deepEqual(after.filter(key => old.has(key)), before, row.path);
    assert.deepEqual(after.filter(key => !old.has(key)), keys, row.path);
    for (const [key, value] of bindings) {
      assert.deepEqual(Object.getOwnPropertyDescriptor(ctx, key),
        { value, writable: true, enumerable: true, configurable: false }, row.path);
    }
  };
}

export function inspectBindings(ctx, row, body, mode) {
  const id = word => {
    const text = spelling(word);
    assert.match(text, /^[$_\p{ID_Start}][$\p{ID_Continue}\u200c\u200d]*$/u);
    return text;
  };
  const bindings = Array.from(body.matchAll(/^var ([^ ;\r\n]+)(?: = (\d+))?;/gmu),
    ([, key, value]) => [id(key), value === undefined ? undefined : Number(value)]);
  assert.ok(bindings.length > 0, row.path);
  const check = inspectGlobals(ctx, row, bindings);
  const expected = Array.from(body.matchAll(/^assert\.sameValue\(([^,]+), (\d+)\);$/gmu),
    ([, key, value]) => [id(key), Number(value)]);
  const seen = [];
  if (expected.length) {
    ctx.assert.sameValue = new Proxy(ctx.assert.sameValue, {
      apply(target, receiver, args) {
        // Normalize only the realm of the argument list. Preserve each value.
        seen.push(Array.from(args));
        return Reflect.apply(target, receiver, args);
      },
    });
  }
  return result => {
    const empty = !expected.length && !/^if \(/mu.test(body);
    assert.equal(result, empty && mode === "strict" ? "use strict" : undefined, row.path);
    check();
    assert.deepEqual(seen, expected.map(([key, value]) => [ctx[key], value]), row.path);
  };
}

export function inspectDeclarations(ctx, row, body, mode) {
  validateUnicode(row);
  const { fields, names } = declarations(row, body);
  const before = Reflect.ownKeys(ctx);
  if (fields) assert.ok(!("_" in ctx));
  const check = fields ? undefined : inspectGlobals(ctx, row, names.map(key => [key, undefined]));
  return result => {
    assert.equal(result, mode === "strict" ? "use strict" : undefined, row.path);
    if (fields) {
      const cls = new Script("_").runInContext(ctx, { timeout: 1000 });
      assert.equal(typeof cls, "function");
      assert.equal(cls.name, "_");
      assert.deepEqual(Reflect.ownKeys(ctx), before, row.path);
      assert.deepEqual(Reflect.ownKeys(cls.prototype), ["constructor"]);
      assert.deepEqual(Reflect.ownKeys(cls).sort(), ["length", "name", "prototype"]);
      return;
    }
    check();
  };
}

// Source text is never interpolated in a term. Each leaf is a literal slice
// from the file, including all its punctuation and line endings. The kernel
// identifies it with a run spelling. A balanced proof composes the slices.
export function unicodeReplay(template, id, row, body, save) {
  assert.ok(typeof id === "string" && /^Case[0-9]+$/.test(id));
  validateUnicode(row);
  const fields = Boolean(unicodeShape(row)[1]);
  const part = row.path.includes("/part-unicode-");
  const head = (fields ? "\n\nclass _ {\n" : "\n\n") + (part ? fields ? "  #_" : "var _" : "");
  const tail = (part ? ";\n" : "") + (fields ? "};\n" : "");
  assert.ok(body.startsWith(head) && body.endsWith(tail), row.path);
  const middle = body.slice(head.length, body.length - tail.length);
  assert.ok(middle.length, row.path);
  const pieces = part ? [middle] : middle.match(/(?:[^\n]*\n){1,192}/gu);
  assert.ok(pieces?.length && head + pieces.join("") + tail === body, row.path);
  save(id + ".first", head);
  save(id + ".last", tail);
  const leaves = pieces.map((text, i) => {
    const path = id + "." + i + ".slice";
    save(path, text);
    return [
      'def segment' + i + ' := include_str "' + path + '"',
      'def points' + i + ' := Unicode.Proposal.runs (unicodeSnapshot% "' + path + '")',
      "theorem agrees" + i + " : segment" + i +
        " = Unicode.middle form (Unicode.expand points" + i + ") := by kernel_rfl",
    ].join("\n");
  });
  function tree(key, lo, hi) {
    if (hi - lo === 1) return key + lo;
    const k = Math.floor((lo + hi) / 2);
    const a = tree(key, lo, k), b = tree(key, k, hi);
    return key === "agrees" ? "(Unicode.join " + a + " " + b + ")" : "(" + a + " ++ " + b + ")";
  }
  return template.replace("SEGMENTS", leaves.join("\n"))
    .replace("TEXT", tree("segment", 0, pieces.length)).replace("RUNS", tree("points", 0, pieces.length))
    .replace("PROOF", tree("agrees", 0, pieces.length));
}

export const unicodeGap = ["start", "part"].flatMap(kind =>
  ["", "-class", "-escaped", "-class-escaped"].map(suffix =>
    "test/language/identifiers/" + kind + "-unicode-17.0.0" + suffix + ".js")).sort();

export const unicodeError = "Invalid or unexpected token";

export function observeUnicodeGap(row, source) {
  validateUnicode(row);
  assert.ok(unicodeGap.includes(row.path), row.path);
  assert.equal(process.versions.unicode, "16.0");
  const part = row.path.includes("/part-unicode-");
  const additions = part ? extra.part : extra.start;
  const pattern = unicodeShape(row)[1] ? /^  #([^;\r\n]+);$/gmu : /^var ([^;\r\n]+);$/gmu;
  const names = Array.from(source.matchAll(pattern), ([, word]) => spelling(word));
  assert.ok(names.some(name => [...name].some(c => {
    const cp = c.codePointAt(0);
    return additions.some(([lo, hi]) => lo <= cp && cp <= hi);
  })), "no Unicode 17 addition in " + row.path);
  for (const mode of row.modes) {
    const text = (mode === "strict" ? '"use strict";\n' : "") + source;
    assert.throws(() => new Script(text, { filename: row.path }),
      e => e?.constructor === SyntaxError && e.name === "SyntaxError" && e.message === unicodeError,
      "unexpected engine change for " + row.path + " in " + mode);
  }
  return row.modes.length;
}
