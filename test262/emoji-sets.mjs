// Observe a fresh execution in addition to the uninstrumented Script.
// Match the two fast paths proved in Test262EmojiSetsCheck. The regex
// need not use a particular implementation-defined .source spelling.
import assert from "node:assert/strict";
import { Script } from "node:vm";
import { scriptContext } from "./realm.mjs";

const root = "test/built-ins/RegExp/";
const table = new Map();
for (const name of ["Basic_Emoji", "Emoji_Keycap_Sequence", "RGI_Emoji_Flag_Sequence",
                    "RGI_Emoji_Tag_Sequence", "RGI_Emoji_Modifier_Sequence",
                    "RGI_Emoji_ZWJ_Sequence", "RGI_Emoji"]) {
  const old = ["Emoji_Keycap_Sequence", "RGI_Emoji_Tag_Sequence", "RGI_Emoji_Flag_Sequence"];
  table.set(root + "property-escapes/generated/strings/" + name + ".js",
    { property: name, edition: old.includes(name) ? "16.0" : "17.0", negative: true });
}
for (const version of ["13.1", "14.0", "15.0", "15.1", "16.0", "17.0"]) {
  table.set(root + "unicodeSets/generated/rgi-emoji-" + version + ".js",
    { property: "RGI_Emoji", edition: version === "17.0" ? "17.0" : "16.0", negative: false });
}

export const emojiSetsEdition = path => table.get(path)?.edition;

export function validateEmojiSets(row) {
  const { path } = row;
  assert.ok(table.has(path), path);
  assert.deepEqual([row.phase, row.type, row.flags, row.modes],
    ["positive", null, [], ["sloppy", "strict"]], path);
  assert.deepEqual(row.features, ["regexp-unicode-property-escapes", "regexp-v-flag"], path);
  assert.deepEqual(row.includes, ["regExpUtils.js"], path);
  assert.deepEqual(row.harness, ["assert.js", "sta.js", "regExpUtils.js"], path);
}

export const emojiProfile = path => {
  const version = emojiSetsEdition(path);
  return version === "17.0" ? "emojiSetsNew" : version === "16.0" ? "emojiSets" : undefined;
};

export function emojiMetadata(row, profile) {
  validateEmojiSets(row);
  assert.equal(emojiProfile(row.path),profile,row.path);
}

function observe(row, source, harness, mode, expected) {
  const { path } = row;
  const ctx = scriptContext();
  const run = (text, filename) => new Script(text, { filename }).runInContext(ctx, { timeout: 2000 });
  for (const name of row.harness) {
    const helper = harness.get(name);
    assert.equal(typeof helper, "string", path);
    run(helper, name);
  }
  const test = ctx.RegExp.prototype.test;
  const events = [];
  let seen = false, re, lists;
  ctx.testPropertyOfStrings = new Proxy(ctx.testPropertyOfStrings, {
    apply(fn, self, args) {
      assert.equal(seen, false, path);
      seen = true;
      assert.equal(args.length, 1, path);
      const [object] = args;
      re = object.regExp;
      assert.ok(re instanceof ctx.RegExp, path);
      assert.equal(re.flags, "v", path);
      assert.equal(re.lastIndex, 0, path);
      assert.equal(object.expression, "\\p{" + expected.property + "}", path);
      const names = ["regExp", "expression", "matchStrings"];
      if (expected.negative) names.push("nonMatchStrings");
      assert.deepEqual(Reflect.ownKeys(object), names, path);
      lists = names.slice(2).map(key => object[key]);
      for (const list of lists) {
        assert.ok(Array.isArray(list) && list.length > 0, path);
        for (let i = 0; i < list.length; ++i) {
          assert.ok(Object.hasOwn(list, i), path);
          assert.equal(typeof list[i], "string", path);
        }
      }
      return Reflect.apply(fn, self, args);
    },
  });
  ctx.Array.prototype.join = new Proxy(ctx.Array.prototype.join, {
    apply(fn, self, args) {
      const i = events.length / 2;
      assert.equal(self, lists?.[i], path);
      assert.deepEqual(Array.from(args), [""], path);
      const input = Reflect.apply(fn, self, args);
      assert.equal(input, Array.from(self).join(""), path);
      events.push({ kind: "join", input });
      return input;
    },
  });
  ctx.RegExp.prototype.test = new Proxy(test, {
    apply(fn, self, args) {
      const prev = events.at(-1);
      assert.equal(prev?.kind, "join", path);
      assert.equal(self, re, path);
      assert.deepEqual(Array.from(args), [prev.input], path);
      const result = Reflect.apply(fn, self, args);
      assert.equal(result, events.length === 1, path);
      assert.equal(self.lastIndex, 0, path);
      events.push({ kind: "test" });
      return result;
    },
  });
  const script = (mode === "strict" ? '"use strict";\n' : "") + source;
  assert.equal(run(script, path), undefined, path);
  assert.equal(seen, true, path);
  assert.deepEqual(events.map(e => e.kind),
    expected.negative ? ["join", "test", "join", "test"] : ["join", "test"], path);
  // The positive side proves single-member inclusion independently of
  // the combined input. No per-negative-item claim is needed or made.
  for (const word of lists[0]) {
    assert.equal(Reflect.apply(test, re, [word]), true, path);
    assert.equal(re.lastIndex, 0, path);
  }
}

export function observeEmojiSets(row, source, harness) {
  validateEmojiSets(row);
  const expected = table.get(row.path);
  assert.equal(process.versions.unicode, expected.edition, row.path);
  for (const mode of row.modes) observe(row, source, harness, mode, expected);
  return row.modes.length;
}
